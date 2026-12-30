import ResponseGames.Threshold

namespace ResponseGames.Neighborhood
open Cover Tree

abbrev System := Nat → Relation

/-- The basic neighborhoods at v consist of x matching v, including
the agreement on digit zero built into Matches. -/
def Basic (U : System) :=
  (∀ n x, U n x x) ∧
  ∀ n x v, Matches (U n) x v → ∃ m, ∀ y, Matches (U m) y x → Matches (U n) y v

def Closed (U : System) (C : Family) :=
  ∀ v, ¬ C v → ∃ n, ∀ x, Matches (U n) x v → ¬ C x

def Loeb (U : System) :=
  ∃ choose : Family → Real, ∀ C, Closed U C → InhabitedSet C → C (choose C)

def UniformPins (U : System) (f : Real → Tree) (row : Real → Strategy) :=
  ∃ W : Nat → Real → Policy, ∀ n i,
    (f i).forces true (W n i) (pin (U n) (predict (row i)))

def Possible (U : System) :=
  ∃ (f : Real → Tree) (row : Real → Strategy),
    (node f).ProjectsBoth ∧ (node f).LiftsBoth ∧ Committed f row ∧ UniformPins U f row

/-- Select a point of an arbitrary closed set by forcing its code into a tag. -/
theorem necessary (dec : Tests) {U : System} {f : Real → Tree} {row}
    (pr : (node f).ProjectsBoth) (lift : Tagged f) (win : UniformPins U f row) :
    Loeb U := by
  obtain ⟨φ,hφ⟩ := pr
  obtain ⟨L,hL⟩ := lift
  obtain ⟨W,hW⟩ := win
  let z := fun i => predict (row i)
  let avoid := fun (C : Family) v n => ∀ x, Matches (U n) x v → ¬ C x
  let idx := fun C v => Least.pick dec (avoid C v)
  let mix := fun C : Family => assemble zeros fun i =>
    @ite Policy (C (z i)) (dec _) (L (z i) i) (W (idx C (z i)) i)
  have hm (C : Family) (hc : Closed U C) :
      (node f).forces false (mix C) (Captures id C) := by
    intro i
    change (f i).forces true (@ite Policy (C (z i)) (dec _) (L (z i) i)
      (W (idx C (z i)) i)) _
    rcases dec.em (C (z i)) with h|h
    · rw [ite_eq_left h]
      exact mono (hL _ _) (fun _ hp => .inl ⟨_,h,hp⟩)
    · rw [ite_eq_right h]
      have e : avoid C (z i) (idx C (z i)) := (Least.spec dec (hc _ h)).1
      exact mono (hW _ i) (fun _ hp => .inr ⟨hp.1,e _ hp.2⟩)
  let T := fun C => φ true (mix C)
  let has := fun (C : Family) a => ∃ x : Real, C x ∧ x 0 = a
  let a := fun C => Least.pick dec (has C)
  refine ⟨fun C => tail (second (sampleAt (T C) (a C))),?_⟩
  rintro C hc ⟨x,hx⟩
  have hf : ∀ p, Follows 1 (T C) p → Captures id C p := hφ true _ _ (hm C hc)
  obtain ⟨u,hu,he⟩ := (Least.spec dec (P := has C) ⟨_,x,hx,rfl⟩).1
  rcases hf (sampleAt (T C) (a C)) (duel_right _ _) with ⟨w,hw,e⟩|⟨hp,_⟩
  · change C (tail (second (sampleAt (T C) (a C))))
    rwa [e,untag]
  obtain ⟨q,hq,eq⟩ := play_II (T C) u
  have same : Through (first q) (first (sampleAt (T C) (a C))) 0 := by
    intro n hn
    rw [Nat.eq_zero_of_le_zero hn,eq]
    exact he.trans (opening (duel_left (script (fun _ => a C)) (T C))).symm
  have hzero : q 1 = 0 := (causal_II hq (duel_right _ _) same).trans hp
  rcases hf q hq with ⟨_,_,e⟩|⟨_,hn⟩
  · exact (Nat.zero_ne_one (hzero.symm.trans (congrFun e 0))).elim
  · rw [eq] at hn
    exact (hn hu).elim

variable (U : System) (b : Real → Real)

/-- Inputs not reached on any of the special branches at canonical openings. -/
def Residual (a : Nat) (x : Real) : Prop :=
  x 0 = a ∧ ¬ ∃ v, b (name v) 0 = 0 ∧ Matches (U (b (name v) 1)) x v

theorem closed (basic : Basic U) (em : ∀ P : Prop, P ∨ ¬P) (a : Nat) :
    Closed U (Residual U b a) := by
  intro v hn
  by_cases hv : v 0 = a
  · obtain ⟨w,hw,h⟩ := (em _).resolve_right (fun e => hn ⟨hv,e⟩)
    obtain ⟨m,hm⟩ := basic.2 _ _ _ h
    exact ⟨m,fun y hy e => e.2 ⟨w,hw,hm y hy⟩⟩
  · exact ⟨0,fun _ h e => hv (h.1.trans e.1)⟩

end ResponseGames.Neighborhood
