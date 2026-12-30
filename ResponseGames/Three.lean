import ResponseGames.Challenge
import ResponseGames.Online
import ResponseGames.Classification

namespace ResponseGames.Tree

def three (out : Real → Real → Real → Real) : Tree :=
  node fun i => node fun b => node fun c => leaf (out i b c)

/-- The first two moves already fix the first two digits, respectively. -/
def Prefixes (out : Real → Real → Real → Real) : Prop :=
  (∀ i b c d e, out i b c 0 = out i d e 0) ∧
  (∀ i b c e, out i b c 1 = out i b e 1)

def LiftsBoth (T : Tree) : Prop :=
  ∃ L : Bool → Strategy → Policy, ∀ a t, T.forces (!a) (L a t) (Follows a.toNat t)

def Decides (T : Tree) (A : Family) : Prop :=
  (∃ s, T.forces true s A) ∨ (∃ t, T.forces false t (fun p => ¬ A p))

theorem force_iff {T : Tree} (proj : T.ProjectsBoth) (lift : T.LiftsBoth)
    (a : Bool) (P : Family) :
    (∃ s, T.forces (!a) s P) ↔ ∃ t, ∀ p, Follows a.toNat t p → P p := by
  obtain ⟨φ,hφ⟩ := proj
  obtain ⟨L,hL⟩ := lift
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨φ a s,hφ a s P hs⟩
  · rintro ⟨t,ht⟩
    exact ⟨L a t,mono (hL a t) ht⟩

theorem decides_iff {T : Tree} (proj : T.ProjectsBoth) (lift : T.LiftsBoth) (A : Family) :
    T.Decides A ↔ Determined A :=
  or_congr (force_iff proj lift false A) (force_iff proj lift true (fun p => ¬ A p))

variable (ok : Real → Real → Bool)

def triple (i b c : Real) := Challenge.out ok i (first b) (second b) c

theorem triple_prefixes : Prefixes (triple ok) :=
  ⟨fun _ _ _ _ _ => (Challenge.head ok _ _ _ _).trans (Challenge.head ok _ _ _ _).symm,
   fun _ _ _ _ => Challenge.reply ok _ _ _ _ _ _⟩

def forward (a : Bool) (s : Policy) : Strategy :=
  if a then Challenge.project (fun i => first (s [i])) else decode (s [])

def backward (a : Bool) (s : Strategy) : Policy :=
  if a then fun _ => weave (encode s) zeros
  else assemble (encode s) (fun _ _ => zeros)

theorem triple_projection (em : ∀ P : Prop, P ∨ ¬P) (h : Missing ok) :
    (three (triple ok)).ProjectsBoth := by
  refine ⟨forward,?_⟩
  intro a s P hP p hp
  cases a with
  | false =>
    change ∀ b, P (triple ok (s []) b (s [s [],b])) at hP
    obtain ⟨r,j,e⟩ := Challenge.left ok em h (s [])
      (fun r j => s [s [],weave r j]) p hp
    have hq := hP (weave r j)
    unfold triple at hq
    rwa [first_weave,second_weave,e] at hq
  | true =>
    change ∀ i c, P (triple ok i (s [i]) c) at hP
    obtain ⟨i,c,e⟩ := Challenge.right ok h (fun i => first (s [i]))
      (fun i => second (s [i])) p hp
    exact e ▸ hP i c

theorem triple_lift : (three (triple ok)).LiftsBoth := by
  refine ⟨backward,?_⟩
  intro a t
  cases a with
  | false => exact fun b => Challenge.lift_left ok t (first b) (second b)
  | true =>
    intro i c
    change Follows 1 t (triple ok i (weave (encode t) zeros) c)
    unfold triple
    rw [first_weave]
    exact Challenge.lift_right ok _ _ _ _

/-- Lifting then projecting agrees with the initial strategy on
the set of compatible plays. -/
theorem round_trip
    (a : Bool) (t : Strategy) (p : Real) :
    Follows a.toNat (forward a (backward a t)) p ↔ Follows a.toNat t p := by
  cases a with
  | false => exact ⟨recover,follows_encode⟩
  | true =>
    change Follows 1 (Challenge.project (fun _ => first (weave (encode t) zeros))) p ↔ _
    simp only [first_weave]
    exact ⟨recover,follows_encode⟩

end ResponseGames.Tree
