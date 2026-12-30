import ResponseGames.NoProjection
import ResponseGames.Least

namespace ResponseGames.Tree

def contexts := prodCode listCode (prodCode boolCode listCode)

/-- A specific real relation determined solely by the labeled tree.
No quantification over policies or projection maps occurs. -/
def instructions (T : Tree) (x y : Real) : Prop :=
  let z := contexts.get x
  T.requirement degrees z.1 z.2.1 z.2.2 (instructionCode.get y)

theorem total_instructions (em : ∀ P : Prop, P ∨ ¬P) (T : Tree) (x : Real) :
    ∃ y, T.instructions x y := by
  let z := contexts.get x
  obtain ⟨w,h⟩ := requirement_total degrees em T z.1 z.2.1 z.2.2
  refine ⟨instructionCode.pack w,?_⟩
  unfold instructions
  rw [instructionCode.round]
  exact h

def comparison (dec : Tests) : degrees.Compare where
  check x y := @decide (degrees.le x y) (dec _)
  spec _ _ := @decide_eq_true_iff _ _

theorem no_guide (dec : Tests) (ad : AD) {T : Tree} (proj : T.ProjectsBoth)
    (g : Guide) : ¬ T.valid degrees g := by
  intro hg
  obtain ⟨a,f,v,hs,h⟩ := guided_side degrees dec.em T (comparison dec) g hg
  exact conflict ad T proj a f v hs h

theorem intrinsic (dec : Tests) (ad : AD) {T : Tree} (proj : T.ProjectsBoth) :
    (∀ x, ∃ y, T.instructions x y) ∧
    ¬ ∃ f : Real → Real, ∀ x, T.instructions x (f x) := by
  refine ⟨total_instructions dec.em T,?_⟩
  rintro ⟨f,h⟩
  let g := fun path a c => instructionCode.get (f (contexts.pack (path,a,c)))
  apply no_guide dec ad proj g
  apply valid_of_requirement
  intro path a c
  have e := h (contexts.pack (path,a,c))
  unfold instructions at e
  rw [contexts.round] at e
  exact e

end ResponseGames.Tree
