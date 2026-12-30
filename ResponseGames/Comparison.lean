import ResponseGames.Fusion
import ResponseGames.Expressions

/-!
A one-game comparison puts any two subsets of Baire space into
nested real-parametrized families. Finite compositions give
transitivity for free. No ordinal Wadge ranks or dependent choices.
-/
namespace ResponseGames

theorem contest_encoded (a : Bool) (s : Strategy) (x : Real) :
    Follows a.toNat s (contest a (encode s) x) := by
  intro n hn
  exact (contest_follows a _ x n hn).trans (encode_spec s _ _)

namespace Comparison

def step (c : Real) (A : Family) : Family := fun x =>
  if c 0 = 1 then A (first (contest false (tail c) x))
  else ¬ A (second (contest true (tail c) x))

theorem compare (ad : AD) (A B : Family) :
    (∃ c, step c A = B) ∨ (∃ c, step c B = A) := by
  rcases ad (fun p => A (first p) ↔ B (second p)) with ⟨s,hs⟩|⟨s,hs⟩
  · refine .inl ⟨tag (encode s),?_⟩
    funext x
    apply propext
    let p := contest false (encode s) x
    have he : second p = x := contest_other false _ _
    have h : A (first p) ↔ B (second p) := hs p (contest_encoded false s x)
    rw [he] at h
    exact h
  · refine .inr ⟨fun i => if i = 0 then 0 else encode s (i-1),?_⟩
    funext x
    apply propext
    let p := contest true (encode s) x
    have he : first p = x := contest_other true _ _
    have h : ¬ (A (first p) ↔ B (second p)) := hs p (contest_encoded true s x)
    rw [he] at h
    have et : tail (fun i => if i = 0 then 0 else encode s (i-1)) = encode s := by
      funext i
      simp [tail]
    unfold step
    rw [et,ite_eq_right (by exact Nat.zero_ne_one)]
    exact ⟨fun hn => (em_of_ad ad _).resolve_right
      (fun ha => h ⟨fun u => (ha u).elim,fun v => (hn v).elim⟩),
      fun ha hb => h ⟨fun _ => hb,fun _ => ha⟩⟩

def act : List Real → Family → Family
  | [],A => A
  | c::cs,A => act cs (step c A)

def image (A : Family) (r : Real) := act (listCode.get r) A

def slice (H : Real → Family → Prop) (A : Family) : Family :=
  fun x => ∃ r, H x (image A r)

theorem covers {H : Real → Family → Prop} {A : Family} {x} (h : H x A) :
    slice H A x := by
  refine ⟨listCode.pack [],?_⟩
  rw [image,listCode.round]
  exact h

theorem step_subset {A B : Family} (h : ∃ c, step c A = B)
    (H : Real → Family → Prop) (x : Real) : slice H B x → slice H A x := by
  obtain ⟨c,rfl⟩ := h
  rintro ⟨r,hr⟩
  refine ⟨listCode.pack (c::listCode.get r),?_⟩
  rw [image,listCode.round]
  exact hr

/-- If the slice below every parameter is small, so is the domain. -/
theorem small_domain (ad : AD) (H : Real → Family → Prop)
    (small : ∀ A, Small (slice H A)) : Small (fun x => ∃ A, H x A) := by
  let L := fun y x => ∀ A, slice H A x → slice H A y
  apply small_lower_sections ad _ L
  · intro x y _ _
    apply (em_of_ad ad _).resolve_right
    intro h
    have counter (a b : Real) (ng : ¬ L a b) : ∃ A, slice H A b ∧ ¬slice H A a := by
      apply (em_of_ad ad _).resolve_right
      intro hn
      exact ng (fun A hb => (em_of_ad ad _).resolve_right (fun e => hn ⟨A,hb,e⟩))
    obtain ⟨A,hy,hx⟩ := counter x y (fun l => h (.inl l))
    obtain ⟨B,hx',hy'⟩ := counter y x (fun l => h (.inr l))
    rcases compare ad A B with l|l
    · exact hx (step_subset l H x hx')
    · exact hy' (step_subset l H y hy)
  · rintro x ⟨A,hx⟩
    exact (small A).sub (fun _ hy => hy.2 A (covers hx))

end Comparison

/-- Perfect partial uniformization for witnesses that are themselves
sets of reals. The conclusion retains a real parametrization of the
witnesses relative to one common set parameter. -/
theorem set_branches (ad : AD) (H : Real → Family → Prop)
    (large : ¬ Small (fun x => ∃ A, H x A)) :
    ∃ A, Nonempty (Branches (fun x r => H x (Comparison.image A r))) := by
  have h : ∃ A, ¬ Small (Comparison.slice H A) := by
    apply (em_of_ad ad _).resolve_right
    intro hn
    exact large (Comparison.small_domain ad H
      (fun A => (em_of_ad ad _).resolve_right (fun e => hn ⟨A,e⟩)))
  obtain ⟨A,hA⟩ := h
  exact ⟨A,branches ad _ hA⟩

end ResponseGames
