import ResponseGames.Pin

namespace ResponseGames.Cover
open Tree

/-- One comparison of the actual I stream with the forecast in the opening.
The strategy projection is committed at the root. -/
def Possible (R : Relation) :=
  ∃ (f : Real → Tree) (row : Real → Strategy),
    (node f).ProjectsBoth ∧ (node f).LiftsBoth ∧ Committed f row ∧
    DecidesWith f (test R row)

theorem threshold (dec : Tests) (ad : AD) (R : Relation) (refl : ∀ x, R x x) :
    Possible R ↔ ¬ UniformReal ∧ Covered R := by
  constructor
  · rintro ⟨f,row,pr,lift,com,hd⟩
    exact ⟨fun u => no_projection ad u _ pr,of_decides dec ad pr (tagged_of_lift lift) refl com hd⟩
  · rintro ⟨hu,l,hl⟩
    obtain ⟨ok,gap⟩ := missing_of_failure dec hu
    exact ⟨part dec R ok,decode,projection dec R ok l gap hl,lifted dec R ok,
      fixed dec R ok dec.em gap,won dec R ok refl⟩

def Same (read : Real → Real) (x y : Real) := read x = read y

theorem image (ad : AD) (read : Real → Real) :
    Covered (Same read) ↔ Small (fun y => ∃ x, read x = y) := by
  constructor
  · rintro ⟨l,hl⟩
    refine ⟨fun n => read (l n),?_⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨n,_,h⟩ := hl x
    exact ⟨n,Eq.symm h⟩
  · rintro ⟨k,hk⟩
    let P := fun n (x : Real) => x 0 = (unpair n).1 ∧ read x = k (unpair n).2
    obtain ⟨l,hl⟩ := countable_choice ad P
    refine ⟨l,fun x => ?_⟩
    obtain ⟨n,e⟩ := hk _ ⟨x,rfl⟩
    have hp : P (pair (x 0) n) x := by simp only [P,unpair_pair,e,and_self]
    have he := hl _ ⟨x,hp⟩
    simp only [P,unpair_pair,e] at he
    exact ⟨_,he.1,he.2.symm⟩

theorem observable (dec : Tests) (ad : AD) (read : Real → Real) :
    Possible (Same read) ↔ ¬ UniformReal ∧ Small (fun y => ∃ x, read x = y) := by
  rw [threshold dec ad (Same read) (fun _ => rfl),image ad read]

end ResponseGames.Cover
