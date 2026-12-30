import ResponseGames.NoProjection
import ResponseGames.Scripts

namespace ResponseGames.Tree

/-- Exactly two moves, each an arbitrary Baire real. -/
def two (out : Real → Real → Real) : Tree :=
  node (fun x => node (fun y => leaf (out x y)))

def switched (ok : Real → Real → Bool) (x y : Real) : Real :=
  against (decode (first x)) (if ok (second x) (first y) then second y else zeros)

def Missing (ok : Real → Real → Bool) : Prop :=
  (∀ x, ∃ y, ok x y = true) ∧ ¬ ∃ f : Real → Real, ∀ x, ok x (f x) = true

theorem two_projection (em : ∀ P : Prop, P ∨ ¬P) {ok : Real → Real → Bool}
    (h : Missing ok) : (two (switched ok)).ProjectsBoth := by
  refine ⟨fun a s => if a then script zeros else decode (first (s [])),?_⟩
  intro a s P hP p hp
  cases a with
  | false =>
    change Follows 0 (decode (first (s []))) p at hp
    change ∀ y, P (switched ok (s []) y) at hP
    obtain ⟨w,hw⟩ := h.1 (second (s []))
    have he := hP (weave w (second p))
    unfold switched at he
    rwa [first_weave,second_weave,ite_eq_left hw,against_eq hp] at he
  | true =>
    change Follows 1 (script zeros) p at hp
    change ∀ x, P (switched ok x (s [x])) at hP
    let r := encode (script (first p))
    have hf : Follows 0 (decode r) p := by
      apply follows_encode
      intro n hn
      unfold script first
      rw [even_index hn]
    have hz : second p = zeros := by
      funext i
      unfold second
      rw [hp _ (by simp)]
      rfl
    have bad : ∃ j, ok j (first (s [weave r j])) ≠ true := by
      apply (em _).resolve_right
      intro hn
      apply h.2
      exact ⟨fun j => first (s [weave r j]),fun j =>
        (em _).resolve_right (fun e => hn ⟨j,e⟩)⟩
    obtain ⟨j,hj⟩ := bad
    have he := hP (weave r j)
    unfold switched at he
    rw [first_weave,second_weave,ite_eq_right hj,← hz,against_eq hf] at he
    exact he

/-- Type-valued excluded middle supplies the Boolean characteristic
function of a predicate. It selects no element of a nonempty real set. -/
theorem missing_of_failure (dec : ∀ p : Prop, Decidable p) (hu : ¬ UniformReal) :
    ∃ ok, Missing ok := by
  have em : ∀ p : Prop, p ∨ ¬p := fun p => @Decidable.em p (dec p)
  apply (em _).resolve_right
  intro hn
  apply hu
  intro R
  let Q := fun x y => (∃ z, R x z) → R x y
  let ok := fun x y => @decide (Q x y) (dec (Q x y))
  have spec (x y : Real) : ok x y = true ↔ Q x y := by
    unfold ok
    exact @decide_eq_true_iff _ _
  have total : ∀ x, ∃ y, ok x y = true := by
    intro x
    rcases em (∃ z, R x z) with ⟨z,hz⟩|h
    · exact ⟨z,(spec _ _).mpr (fun _ => hz)⟩
    · exact ⟨zeros,(spec _ _).mpr (fun e => (h e).elim)⟩
  have sel : ∃ f : Real → Real, ∀ x, ok x (f x) = true :=
    (em _).resolve_right (fun he => hn ⟨ok,total,he⟩)
  obtain ⟨f,hf⟩ := sel
  exact ⟨f,fun x => (spec _ _).mp (hf x)⟩

/-- Over classical logic and AD, nonuniformizability is exactly the
condition for existence. A two-move tree already suffices. -/
theorem classification (dec : ∀ p : Prop, Decidable p) (ad : AD) :
    ((∃ T : Tree, T.ProjectsBoth) ↔ ¬ UniformReal) ∧
    ((∃ out, (two out).ProjectsBoth) ↔ ¬ UniformReal) := by
  have necessary : (∃ T : Tree, T.ProjectsBoth) → ¬ UniformReal := by
    rintro ⟨T,h⟩ u
    exact no_projection ad u T h
  have sufficient : ¬ UniformReal → ∃ out, (two out).ProjectsBoth := by
    intro hu
    obtain ⟨ok,h⟩ := missing_of_failure dec hu
    exact ⟨_,two_projection (em_of_ad ad) h⟩
  exact ⟨⟨necessary,fun hu => (sufficient hu).elim (fun _ h => ⟨_,h⟩)⟩,
    ⟨fun e => necessary (e.elim (fun _ h => ⟨_,h⟩)),sufficient⟩⟩

end ResponseGames.Tree
