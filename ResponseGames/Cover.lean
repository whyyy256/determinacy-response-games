import ResponseGames.Disclosure
import ResponseGames.Escape

namespace ResponseGames.Cover
open Tree

abbrev Relation := Real → Real → Prop
def Matches (R : Relation) (x v : Real) := v 0 = x 0 ∧ R x v
def Covered (R : Relation) := ∃ l : Nat → Real, ∀ x, ∃ n, Matches R x (l n)

def predict (s : Strategy) : Real := first (against s zeros)
def pin (R : Relation) (v p : Real) : Prop := p 1 = 0 ∧ Matches R (first p) v
def test (R : Relation) (row : Real → Strategy) (i p : Real) :=
  ¬ pin R (predict (row i)) p

/-- A projected strategy following the switched policy can be used
to read an element outside A at any first digit with an uncovered input. -/
def switched (R : Relation) (A : Family) (p : Real) :=
  (∃ v, ¬ A v ∧ second p = tag v) ∨ (∃ v, A v ∧ pin R v p)

def sampleAt (t : Strategy) (a : Nat) := duel (script (fun _ => a)) t

theorem outside {R A t a} (h : ∀ p, Follows 1 t p → switched R A p)
    (x : Real) (hx : x 0 = a) (miss : ∀ v, A v → ¬ Matches R x v) :
    ¬ A (tail (second (sampleAt t a))) := by
  rcases h (sampleAt t a) (duel_right _ _) with ⟨v,hv,e⟩|⟨_,_,hp,_⟩
  · rwa [e,untag]
  obtain ⟨q,hq,eq⟩ := play_II t x
  have same : Through (first q) (first (sampleAt t a)) 0 := by
    intro n hn
    rw [Nat.eq_zero_of_le_zero hn,eq]
    exact hx.trans (opening (duel_left (script (fun _ => a)) t)).symm
  have he : q 1 = 0 := (causal_II hq (duel_right _ _) same).trans hp
  rcases h q hq with ⟨_,_,e⟩|⟨v,hv,_,hm⟩
  · exact (Nat.zero_ne_one (he.symm.trans (congrFun e 0))).elim
  · rw [eq] at hm
    exact (miss v hv hm).elim

theorem necessary (dec : Tests) (ad : AD) {f : Real → Tree}
    (proj : (node f).ProjectsBoth) (lift : Tagged f) {R : Relation}
    (z : Real → Real) (g : Real → Policy)
    (h : ∀ i, (f i).forces true (g i) (pin R (z i))) : Covered R := by
  obtain ⟨φ,hφ⟩ := proj
  obtain ⟨L,hL⟩ := lift
  letI := dec
  let mix := fun A : Family => assemble zeros fun i =>
    if A (z i) then g i else L (z i) i
  have hm (A : Family) : (node f).forces false (mix A) (switched R A) := by
    intro i
    change (f i).forces true (if A (z i) then g i else L (z i) i) _
    by_cases he : A (z i)
    · rw [ite_eq_left he]
      exact mono (h i) (fun _ hp => .inr ⟨_,he,hp⟩)
    · rw [ite_eq_right he]
      exact mono (hL _ _) (fun _ hp => .inl ⟨_,he,hp⟩)
  let C := fun (a : Nat) (l : Real) => ∀ x : Real, x 0 = a → ∃ n, Matches R x (column n l)
  have each (a : Nat) : ∃ l, C a l := by
    obtain ⟨A,⟨k,hk⟩,ha⟩ := no_escape ad (fun A =>
      tail (second (sampleAt (φ true (mix A)) a)))
    refine ⟨fun n => k (unpair n).1 (unpair n).2,?_⟩
    intro x hx
    apply (em_of_ad ad _).resolve_right
    intro hn
    refine outside (hφ true _ _ (hm A)) x hx ?_ ha
    intro v hv hmatch
    obtain ⟨n,rfl⟩ := hk v hv
    have e : column n (fun m => k (unpair m).1 (unpair m).2) = k n := by
      funext; simp [column]
    exact hn ⟨n,by rwa [e]⟩
  obtain ⟨l,hl⟩ := countable_choice ad C
  refine ⟨fun n => column (unpair n).2 (l (unpair n).1),fun x => ?_⟩
  obtain ⟨n,hn⟩ := hl _ (each _) x rfl
  exact ⟨pair (x 0) n,by simpa only [unpair_pair] using hn⟩

theorem of_decides (dec : Tests) (ad : AD) {f : Real → Tree}
    (proj : (node f).ProjectsBoth) (lift : Tagged f) {R : Relation}
    (refl : ∀ x, R x x) {row} (com : Committed f row)
    (hd : DecidesWith f (test R row)) : Covered R := by
  rcases hd with ⟨i,s,h⟩|⟨g,hg⟩
  · exact (com i s _ h _ (against_I _ zeros)
      ⟨congrFun (against_II _ zeros) 0,rfl,refl _⟩).elim
  · exact necessary dec ad proj lift (fun i => predict (row i)) g
      (fun i => mono (hg i) (fun _ h => (em_of_ad ad _).resolve_right h))

end ResponseGames.Cover
