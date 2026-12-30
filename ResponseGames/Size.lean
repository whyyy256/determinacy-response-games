import ResponseGames.Approximations
import ResponseGames.Arbitrary

namespace ResponseGames.Tickets

variable {E : Type} {π : E → Real}

/-- Even a family of tickets parametrized by sets of reals can
only witness countably many different values. The parameter may
be combined with the desired value itself. -/
theorem small_presented (ad : AD) (h : LocalChoice π)
    (F : Real → Family → E) :
    Small (fun y => ∃ A, π (F y A) = y) := by
  apply Comparison.small_domain ad (fun y A => π (F y A) = y)
  intro A
  let f := fun r => F (first r) (Comparison.image A (second r))
  let g := fun r e => e = f r
  have hg : Functional g := ⟨fun _ => ⟨_,rfl⟩,fun _ _ _ a b => a.trans b.symm⟩
  obtain ⟨pick,hp⟩ := h.2
  apply (Template.listed ad (hp g hg)).sub
  rintro y ⟨r,he⟩
  refine ⟨weave y r,_,rfl,?_⟩
  unfold f
  rwa [first_weave,second_weave]

theorem no_presentation (ad : AD) (h : LocalChoice π)
    (F : Real → Family → E) (cover : ∀ y, ∃ A, π (F y A) = y) : False :=
  small_false ((small_presented ad h F).sub (fun y _ => cover y))

/-- An ordinal index of the code can be minimized for each pair (y,A).
The formulation only requires a selector on the index type. -/
theorem no_ordinal_codes (ad : AD) (h : LocalChoice π) {J : Type}
    (least : (J → Prop) → J) (spec : ∀ P : J → Prop, (∃ j, P j) → P (least P))
    (F : J → Family → E) (onto : ∀ e, ∃ j A, F j A = e) : False := by
  let code := fun y A => F (least (fun j => π (F j A) = y)) A
  apply no_presentation ad h code
  intro y
  obtain ⟨e,rfl⟩ := h.1 y
  obtain ⟨j,A,he⟩ := onto e
  exact ⟨A,spec (fun k => π (F k A) = π e) ⟨j,congrArg π he⟩⟩

/-- A graph formulation of Dedekind finiteness. Some value occurs
arbitrarily late in each sequence. -/
def Repeats (X : Type) :=
  ∀ g : Nat → X → Prop, Functional g → ∃ e, ∀ n, ∃ m, n ≤ m ∧ g m e

theorem discrete (ad : AD) (rep : Repeats E) {g : Real → E → Prop} (hg : Functional g)
    (S : Family) : Neighborhood.Closed Neighborhood.cylinder
      (fun y => image π g y ∧ S y) := by
  intro v hn
  apply (em_of_ad ad _).resolve_right
  intro bad
  let Q := fun n x => ∃ e, g x e ∧ Through (π e) v n ∧ S (π e)
  have ex (n : Nat) : ∃ x, Q n x := by
    apply (em_of_ad ad _).resolve_right
    intro empty
    apply bad
    refine ⟨n,?_⟩
    rintro _ h ⟨⟨x,e,he,rfl⟩,hs⟩
    exact empty ⟨x,e,he,h.2,hs⟩
  obtain ⟨f,hf⟩ := countable_choice ad Q
  obtain ⟨e,he⟩ := rep (fun n => g (f n))
    ⟨fun _ => hg.1 _,fun _ => hg.2 _⟩
  have near (n) : ∃ m, g (f m) e ∧ π e n = v n ∧ S (π e) := by
    obtain ⟨m,l,h⟩ := he n
    obtain ⟨a,ha,ht,hs⟩ := hf m (ex m)
    have eq := hg.2 _ _ _ h ha
    subst a
    exact ⟨m,h,ht n l,hs⟩
  have eq : π e = v := by
    funext n
    obtain ⟨_,_,h,_⟩ := near n
    exact h
  obtain ⟨m,h,_,hs⟩ := near 0
  exact hn ⟨⟨f m,e,h,eq⟩,(congrArg S eq).mp hs⟩

theorem of_repeats (dec : Tests) (ad : AD) (rep : Repeats E)
    (onto : ∀ y, ∃ e, π e = y) : LocalChoice π := by
  obtain ⟨choose,hc⟩ := Neighborhood.cylinder_loeb dec
  exact ⟨onto,fun g S => choose (fun y => image π g y ∧ S y),
    fun g hg S h => hc _ (discrete ad rep hg S) h⟩

theorem conditional (dec : Tests) (ad : AD) (rep : Repeats E)
    (onto : ∀ y, ∃ e, π e = y) :
    ∃ P : Protocol Real E, P.HasProjection ∧ ∀ A, P.Determines A :=
  realize π dec ad (of_repeats dec ad rep onto)

end ResponseGames.Tickets
