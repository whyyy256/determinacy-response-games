import ResponseGames.Coding

/-!
Well-founded, fully branching real games with a play at each leaf.
The degree structure is abstract. The only facts used by the recursion
are transitivity and an explicit operation escaping each lower cone.
-/
namespace ResponseGames

/-- false is I, true is II. -/
def moves (a : Bool) (p : Real) := if a then second p else first p

structure Degrees where
  le : Real → Real → Prop
  trans : ∀ {x y z}, le x y → le y z → le x z
  escape : Real → Real
  escapes : ∀ x, ¬ le (escape x) x

namespace Degrees
variable (D : Degrees)

def Same (x y : Real) := D.le x y ∧ D.le y x

def Test (a : Bool) (d p : Real) : Prop :=
  ¬ D.le (moves a p) d ∨ ¬ D.le d (moves (!a) p)

/-- A finite stack encodes the targets encountered by recursion. -/
def target (a : Bool) (p : Real) : List Real → Prop
  | [] => True
  | z::zs => ¬ target (!a) p zs ∨ D.le z (moves a p)

/-- The comparison test can be prepared once by real uniformization. -/
structure Compare where
  check : Real → Real → Bool
  spec : ∀ x y, check x y = true ↔ D.le x y

theorem compare_exists (em : ∀ P : Prop, P ∨ ¬P) (u : UniformReal) :
    Nonempty D.Compare := by
  obtain ⟨f,hf⟩ := selectCoded u realPair boolCode
    (fun p b => b = true ↔ D.le p.1 p.2)
  refine ⟨fun x y => f (x,y), fun x y => hf (x,y) ?_⟩
  rcases em (D.le x y) with h|h
  · exact ⟨true,fun _ => h,fun _ => rfl⟩
  · exact ⟨false,fun e => by contradiction,fun e => (h e).elim⟩

end Degrees

inductive Tree where
  | leaf (p : Real)
  | node (children : Real → Tree)

abbrev Policy := List Real → Real

def follow (s : Policy) (x : Real) : Policy := fun xs => s (x::xs)

def assemble (m : Real) (g : Real → Policy) : Policy
  | [] => m
  | x::xs => g x xs

namespace Tree
open Degrees

/-- own = true if the policy controls this turn. -/
def forces : Tree → Bool → Policy → (Real → Prop) → Prop
  | .leaf p,_,_,P => P p
  | .node f,true,s,P => (f (s [])).forces false (follow s (s [])) P
  | .node f,false,s,P => ∀ x, (f x).forces true (follow s x) P

/-- Policy projection in payoff form. Every payoff forced by the
policy is forced by its ordinary projection, with no dependence on the payoff. -/
def ProjectsBoth (T : Tree) : Prop :=
  ∃ φ : Bool → Policy → Strategy, ∀ a s P, T.forces (!a) s P →
    ∀ p, Follows a.toNat (φ a s) p → P p

variable (D : Degrees)

def positive : Tree → Bool → List Real → Prop
  | .leaf p,a,c => D.target a p c
  | .node f,a,c => ∃ x z, ¬ positive (f x) (!a) (z::c)

abbrev Guide := List Real → Bool → List Real → Option (Real × Real)

def descend (g : Guide) (x : Real) : Guide := fun h => g (x::h)

/-- A negative label at an internal node means every challenge
leads to a positive label for the other player. -/
def valid : Tree → Guide → Prop
  | .leaf _,_ => True
  | .node f,g =>
    (∀ a c, match g [] a c with
      | some (x,z) => ¬ (f x).positive D (!a) (z::c)
      | none => ∀ x z, (f x).positive D (!a) (z::c)) ∧
    ∀ x, valid (f x) (descend g x)

def requirement (T : Tree) (h : List Real) (a : Bool) (c : List Real)
    (w : Option (Real × Real)) : Prop :=
  match T,h with
  | .leaf _,_ => True
  | .node f,[] =>
    match w with
    | some (x,z) => ¬ (f x).positive D (!a) (z::c)
    | none => ∀ x z, (f x).positive D (!a) (z::c)
  | .node f,x::xs => requirement (f x) xs a c w
termination_by structural h

theorem requirement_total (em : ∀ P : Prop, P ∨ ¬P) (T : Tree) (h : List Real)
    (a : Bool) (c : List Real) : ∃ w, T.requirement D h a c w := by
  induction h generalizing T with
  | nil =>
    cases T with
    | leaf => exact ⟨none,trivial⟩
    | node f =>
      rcases em ((node f).positive D a c) with ⟨x,z,h⟩|h
      · exact ⟨some (x,z),h⟩
      · refine ⟨none,?_⟩
        rw [requirement]
        exact fun x z => (em _).resolve_right (fun e => h ⟨x,z,e⟩)
  | cons x xs ih =>
    cases T with
    | leaf => exact ⟨none,trivial⟩
    | node f => exact ih (f x)

theorem valid_of_requirement (T : Tree) (g : Guide)
    (h : ∀ path a c, T.requirement D path a c (g path a c)) : T.valid D g := by
  induction T generalizing g with
  | leaf => trivial
  | node f ih =>
    rw [valid]
    exact ⟨h [],fun x => ih x (descend g x) (fun path => h (x::path))⟩

def instructionCode : Code (Option (Real × Real)) where
  pack
    | none => zeros
    | some xy => tag (realPair.pack xy)
  get r := if r 0 = 0 then none else some (realPair.get (tail r))
  round := by
    intro w
    cases w with
    | none => rfl
    | some xy =>
      rw [ite_eq_right (by exact Nat.one_ne_zero),untag,realPair.round]

theorem guide_exists (em : ∀ P : Prop, P ∨ ¬P) (u : UniformReal) (T : Tree) :
    ∃ g, T.valid D g := by
  obtain ⟨f,hf⟩ := selectCoded u (prodCode listCode (prodCode boolCode listCode))
    instructionCode (fun args w => T.requirement D args.1 args.2.1 args.2.2 w)
  refine ⟨fun path a c => f (path,a,c),valid_of_requirement D T _ ?_⟩
  intro path a c
  exact hf (path,a,c) (requirement_total D em T path a c)

end Tree
end ResponseGames
