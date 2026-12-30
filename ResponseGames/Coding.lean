import ResponseGames.Probe

/-!
A small library of explicit codes. Uniformization is stated with arbitrary
values off the domain. Here the result is a function, not just a graph.
-/
namespace ResponseGames

structure Code (X : Type) where
  pack : X → Real
  get : Real → X
  round : ∀ x, get (pack x) = x

def UniformReal : Prop :=
  ∀ R : Real → Real → Prop, ∃ f : Real → Real,
    ∀ x, (∃ y, R x y) → R x (f x)

theorem selectCoded {X Y : Type} (u : UniformReal) (cx : Code X) (cy : Code Y)
    (R : X → Y → Prop) :
    ∃ f : X → Y, ∀ x, (∃ y, R x y) → R x (f x) := by
  obtain ⟨f,hf⟩ := u (fun x y => R (cx.get x) (cy.get y))
  refine ⟨fun x => cy.get (f (cx.pack x)), ?_⟩
  rintro x ⟨y,hy⟩
  have h := hf (cx.pack x) ⟨cy.pack y,by rwa [cx.round,cy.round]⟩
  rwa [cx.round] at h

def realCode : Code Real := ⟨id,id,fun _ => rfl⟩

def natCode : Code Nat :=
  ⟨fun n _ => n,fun x => x 0,fun _ => rfl⟩

def boolCode : Code Bool :=
  ⟨fun b _ => if b then 1 else 0,fun x => x 0 == 1,by intro b; cases b <;> rfl⟩

def prodCode {X Y : Type} (cx : Code X) (cy : Code Y) : Code (X × Y) where
  pack p := weave (cx.pack p.1) (cy.pack p.2)
  get r := (cx.get (first r),cy.get (second r))
  round := by
    rintro ⟨x,y⟩
    simp only [first_weave,second_weave,cx.round,cy.round]

def packList : List Real → Real
  | [] => zeros
  | r::rs => weave r (packList rs)

def getList : Nat → Real → List Real
  | 0,_ => []
  | n+1,x => first x :: getList n (second x)

def listCode : Code (List Real) where
  pack xs := weave (natCode.pack xs.length) (packList xs)
  get r := getList (natCode.get (first r)) (second r)
  round xs := by
    rw [first_weave,second_weave,natCode.round]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.length_cons,packList,getList,first_weave,second_weave,ih]

def realPair := prodCode realCode realCode

end ResponseGames
