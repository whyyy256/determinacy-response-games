import ResponseGames.Tree

namespace ResponseGames.Tree
open Degrees

theorem mono {T : Tree} {own : Bool} {s : Policy} {P Q : Real → Prop}
    (h : T.forces own s P) (imp : ∀ p, P p → Q p) : T.forces own s Q := by
  induction T generalizing s own with
  | leaf p => exact imp p h
  | node f ih =>
    cases own with
    | false => exact fun x => ih x (h x)
    | true => exact ih (s []) h

variable (D : Degrees)

/-- The bound in a positive certificate is a real. It is computed
from the node and guide alone, independently of the parameter d. -/
def bound : Tree → Guide → Bool → List Real → Real
  | .leaf p,_,a,_ => D.escape (moves (!a) p)
  | .node _,g,a,c => ((g [] a c).getD (zeros,zeros)).2

variable (cmp : D.Compare)

def challenge (T : Tree) (g : Guide) (a : Bool) (c : List Real) (d : Real) : Real :=
  let v := T.bound D g a (zeros::c)
  if cmp.check v d then zeros else v

/-- One policy for the winning side. Values at turns of the other
side and on histories outside play are immaterial. -/
def plan : Tree → Guide → Bool → List Real → Real → Policy
  | .leaf _,_,_,_,_ => fun _ => zeros
  | .node f,g,a,c,d =>
    match g [] a c with
    | some (x,z) =>
        assemble x (fun y => plan (f y) (descend g y) (!a) (z::c) d)
    | none =>
        assemble zeros (fun y =>
          let g' := descend g y
          let z := challenge D cmp (f y) g' (!a) c d
          plan (f y) g' (!a) (z::c) d)

theorem plan_same (T : Tree) (g : Guide) (a : Bool) (c : List Real) {d e : Real}
    (he : D.Same d e) : T.plan D cmp g a c d = T.plan D cmp g a c e := by
  have hcheck (x : Real) : cmp.check x d = cmp.check x e := by
    have h : cmp.check x d = true ↔ cmp.check x e = true := by
      rw [cmp.spec,cmp.spec]
      exact ⟨fun z => D.trans z he.1, fun z => D.trans z he.2⟩
    cases hd : cmp.check x d <;> cases hx : cmp.check x e <;> simp_all only
      [Bool.false_eq_true,iff_false,iff_true,not_true_eq_false]
  induction T generalizing g a c with
  | leaf => rfl
  | node f ih =>
    rw [plan,plan]
    cases g [] a c with
    | some v =>
      cases v with
      | mk x z =>
        exact congrArg (assemble x) (funext fun y => ih y _ _ (z::c))
    | none =>
      apply congrArg (assemble zeros)
      funext y
      simp only [challenge,hcheck]
      exact ih _ _ _ _

def good (T : Tree) (g : Guide) (a : Bool) (c : List Real) (d p : Real) : Prop :=
  D.Test a d p ∨ (D.target a p c ∧ ¬ D.le (T.bound D g a c) (moves (!a) p))

def bad (a : Bool) (c : List Real) (d p : Real) : Prop :=
  D.Test (!a) d p ∨ ¬ D.target a p c

theorem use_challenge (T : Tree) (g : Guide) (a : Bool) (c : List Real) (d p : Real)
    (h : T.good D g (!a) (T.challenge D cmp g (!a) c d :: c) d p) :
    bad D a c d p := by
  rcases h with ht|⟨hc,hb⟩
  · exact .inl ht
  let v := T.bound D g (!a) (zeros::c)
  unfold challenge at hc hb
  change D.target (!a) p ((if cmp.check v d then zeros else v)::c) at hc
  change ¬ D.le (T.bound D g (!a) ((if cmp.check v d then zeros else v)::c))
    (moves (!(!a)) p) at hb
  by_cases hv : cmp.check v d = true
  · rw [ite_eq_left hv] at hb
    exact .inl (.inr (fun hd => hb (D.trans ((cmp.spec _ _).mp hv) hd)))
  · rw [ite_eq_right hv,Degrees.target,Bool.not_not] at hc
    rcases hc with hn | hl
    · exact .inr hn
    · exact .inl (.inl fun he => hv ((cmp.spec _ _).mpr (D.trans hl he)))

theorem plan_spec (em : ∀ P : Prop, P ∨ ¬P) (T : Tree) (g : Guide) (hg : T.valid D g)
    (a : Bool) (c : List Real) (d : Real) :
    (T.positive D a c → T.forces true (T.plan D cmp g a c d) (T.good D g a c d)) ∧
    (¬ T.positive D a c → T.forces false (T.plan D cmp g a c d) (bad D a c d)) := by
  induction T generalizing g a c with
  | leaf p =>
    exact ⟨fun hp => .inr ⟨hp,D.escapes _⟩,fun hn => .inr hn⟩
  | node f ih =>
    rw [valid] at hg
    have hv := hg.1 a c
    rw [plan]
    cases e : g [] a c with
    | some w =>
      rcases w with ⟨x,z⟩
      rw [e] at hv
      constructor
      · intro _
        have h := (ih x _ (hg.2 x) (!a) (z::c)).2 hv
        apply mono h
        intro p hp
        unfold bad at hp
        rw [Degrees.target,Bool.not_not] at hp
        rcases hp with htest|hn
        · exact .inl htest
        · have hc := (em (D.target a p c)).resolve_right (fun h => hn (.inl h))
          refine .inr ⟨hc,?_⟩
          rw [bound,e]
          exact fun h => hn (.inr h)
      · exact fun hn => (hn ⟨x,z,hv⟩).elim
    | none =>
      rw [e] at hv
      constructor
      · rintro ⟨x,z,h⟩
        exact (h (hv x z)).elim
      · intro _ x
        let z := challenge D cmp (f x) (descend g x) (!a) c d
        have h := (ih x _ (hg.2 x) (!a) (z::c)).1 (hv x z)
        exact mono h (use_challenge D cmp (f x) (descend g x) a c d)

end ResponseGames.Tree
