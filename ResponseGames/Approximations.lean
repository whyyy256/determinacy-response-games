import ResponseGames.Loeb

namespace ResponseGames.Neighborhood
open Tree

def cylinder : System := fun n x v => Through x v n

theorem cylinder_basic : Basic cylinder := by
  refine ⟨fun _ _ _ _ => rfl,?_⟩
  intro n x v h
  exact ⟨n,fun _ g => ⟨h.1.trans g.1,fun j hj => (g.2 j hj).trans (h.2 j hj)⟩⟩

/-- Extend along the least next digit still met by C. -/
noncomputable def greedy (dec : Tests) (C : Family) (n : Nat) : Nat :=
  Least.pick dec (fun d => ∃ x, C x ∧ x n = d ∧
    ∀ j, (_h : j < n) → x j = greedy dec C j)
termination_by n

theorem greedy_prefix (dec : Tests) {C : Family} (h : InhabitedSet C) (n : Nat) :
    ∃ x, C x ∧ ∀ j, j < n → x j = greedy dec C j := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := h
    exact ⟨x,hx,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    obtain ⟨x,hx,he⟩ := ih
    let P := fun d => ∃ y, C y ∧ y n = d ∧ ∀ j, j < n → y j = greedy dec C j
    obtain ⟨y,hy,eq,e⟩ := (Least.spec dec (P := P) ⟨_,x,hx,rfl,he⟩).1
    refine ⟨y,hy,?_⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l|l
    · exact e j l
    · subst j
      rw [greedy]
      exact eq

theorem cylinder_loeb (dec : Tests) : Loeb cylinder := by
  refine ⟨greedy dec,?_⟩
  intro C hc h
  apply (dec.em _).resolve_right
  intro hn
  obtain ⟨n,he⟩ := hc _ hn
  obtain ⟨x,hx,hat⟩ := greedy_prefix dec h (n+1)
  exact he x ⟨(hat 0 (Nat.zero_lt_succ n)).symm,
    fun i hi => hat i (Nat.lt_succ_of_le hi)⟩ hx

def limit (U : System) : Cover.Relation := fun x v => ∀ n, U n x v

theorem no_limit (dec : Tests) (ad : AD) {f : Real → Tree} {row}
    (pr : (node f).ProjectsBoth) (lift : Tagged f) (com : Committed f row) :
    ¬ DecidesWith f (Cover.test (limit cylinder) row) := by
  intro hd
  obtain ⟨l,hl⟩ := Cover.of_decides dec ad pr lift
    (fun _ _ _ _ => rfl) com hd
  apply small_false
  refine ⟨l,fun x _ => ?_⟩
  obtain ⟨n,_,e⟩ := hl x
  exact ⟨n,funext fun i => (e i i (Nat.le_refl _)).symm⟩

/-- One protocol, a uniformly winning family of finite comparisons,
and an undetermined intersection. -/
theorem finite_vs_limit (dec : Tests) (ad : AD) (hu : ¬ UniformReal) :
    ∃ f : Real → Tree, (node f).ProjectsBoth ∧ (node f).LiftsBoth ∧
      Committed f decode ∧ UniformPins cylinder f decode ∧
      ¬ DecidesWith f (Cover.test (limit cylinder) decode) := by
  obtain ⟨D,h⟩ := missing_of_failure dec hu
  have pr := projection dec cylinder D h cylinder_basic (cylinder_loeb dec)
  have lift := lifted dec cylinder D
  have com := fixed dec cylinder D h
  exact ⟨_,pr,lift,com,pins dec cylinder D cylinder_basic,
    no_limit dec ad pr (tagged_of_lift lift) com⟩

/-- A neighborhood of the diagonal can vary arbitrarily with the forecast. -/
theorem open_test (dec : Tests) {f : Real → Tree} {row}
    (win : UniformPins cylinder f row) :
    ∃ L : Cover.Relation → Real → Policy,
      ∀ R, (∀ v, ∃ n, ∀ x, Through x v n → R x v) →
        ∀ i, (f i).forces true (L R i) (Cover.pin R (Cover.predict (row i))) := by
  obtain ⟨W,hW⟩ := win
  let P := fun (R : Cover.Relation) v n => ∀ x, Through x v n → R x v
  refine ⟨fun R i => W (Least.pick dec (P R (Cover.predict (row i)))) i,?_⟩
  intro R h i
  exact mono (hW _ i) (fun _ hp => ⟨hp.1,hp.2.1,(Least.spec dec (h _)).1 _ hp.2.2⟩)

end ResponseGames.Neighborhood
