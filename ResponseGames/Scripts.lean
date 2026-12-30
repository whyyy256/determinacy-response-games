import ResponseGames.Index

/-! An explicit right inverse for finite-history coding, with no
uniformization hypothesis. Unused and malformed indices are harmless. -/
namespace ResponseGames

private def trySecond (a k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if pair a (n+1) = k then n+1 else trySecond a k n

private theorem trySecond_ok (a b n : Nat) (hb : b ≤ n) :
    trySecond a (pair a b) n = b := by
  induction n with
  | zero => exact (Nat.eq_zero_of_le_zero hb).symm
  | succ n ih =>
    rw [trySecond]
    split
    next e => exact (pair_inj e).2
    next ne =>
      rcases Nat.lt_or_eq_of_le hb with l|e
      · exact ih (Nat.le_of_lt_succ l)
      · exact (ne (congrArg (pair a) e.symm)).elim

private def searchPair (k : Nat) : Nat → Nat × Nat
  | 0 => (0,trySecond 0 k k)
  | n+1 =>
    let b := trySecond (n+1) k k
    if pair (n+1) b = k then (n+1,b) else searchPair k n

private theorem pairBounds (a b : Nat) : a ≤ pair a b ∧ b ≤ pair a b := by
  refine ⟨Nat.le_add_left _ _,?_⟩
  have h : b ≤ a+b := Nat.le_add_left _ _
  have g : ∀ n : Nat, n ≤ n*n := by
    intro n
    cases n with
    | zero => exact Nat.le_refl _
    | succ n =>
      rw [Nat.mul_succ]
      exact Nat.le_add_left _ _
  exact Nat.le_trans (Nat.le_trans h (g _)) (Nat.le_add_right _ _)

private theorem search_ok (a b n : Nat) (ha : a ≤ n) :
    searchPair (pair a b) n = (a,b) := by
  induction n with
  | zero =>
    have e := Nat.eq_zero_of_le_zero ha
    subst a
    rw [searchPair,trySecond_ok _ _ _ (pairBounds _ _).2]
  | succ n ih =>
    simp only [searchPair]
    split
    next he =>
      obtain ⟨h1,h2⟩ := pair_inj he
      exact Prod.ext h1 h2
    next ne =>
      rcases Nat.lt_or_eq_of_le ha with l|e
      · exact ih (Nat.le_of_lt_succ l)
      · subst a
        rw [trySecond_ok _ _ _ (pairBounds _ _).2] at ne
        exact (ne rfl).elim

def unpair (k : Nat) := searchPair k k

@[simp] theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a,b) :=
  search_ok _ _ _ (pairBounds _ _).1

def unhist : Nat → Nat → Nat × Real
  | 0,_ => (0,zeros)
  | _+1,0 => (0,zeros)
  | fuel+1,k+1 =>
    let ab := unpair k
    let nx := unhist fuel ab.1
    (nx.1+1,fun i => if i = nx.1 then ab.2 else nx.2 i)

theorem hist_bound (n : Nat) (p : Real) : n ≤ hist n p := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_succ (Nat.le_trans ih (pairBounds _ _).1)

theorem unhist_hist (n fuel : Nat) (p : Real) (h : n ≤ fuel) :
    unhist fuel (hist n p) = (n,cut p n) := by
  induction n generalizing fuel with
  | zero =>
    have e : cut p 0 = zeros := by funext; simp [cut,zeros]
    rw [e]
    cases fuel <;> rfl
  | succ n ih =>
    cases fuel with
    | zero => exact (Nat.not_succ_le_zero _ h).elim
    | succ f =>
      simp only [hist,unhist,unpair_pair,ih f (Nat.le_of_succ_le_succ h)]
      refine Prod.ext ?_ ?_
      · rfl
      funext i
      change (if i = n then p n else cut p n i) = cut p (n+1) i
      unfold cut
      by_cases hi : i = n
      · subst i
        rw [ite_eq_left rfl,ite_eq_left (Nat.lt_succ_self _)]
      · rw [ite_eq_right hi]
        by_cases l : i < n
        · rw [ite_eq_left l,ite_eq_left (Nat.lt_succ_of_lt l)]
        · have k : ¬ i < n+1 := fun e => hi (Nat.eq_of_lt_succ_of_not_lt e l)
          rw [ite_eq_right l,ite_eq_right k]

def encode (s : Strategy) : Real := fun k =>
  let nx := unhist k k
  s nx.1 nx.2

theorem encode_spec (s : Strategy) (n : Nat) (p : Real) :
    decode (encode s) n (cut p n) = s n (cut p n) := by
  unfold decode encode
  rw [hist_cut,unhist_hist n _ p (hist_bound n p)]

theorem follows_encode {a : Nat} {s : Strategy} {p : Real} (h : Follows a s p) :
    Follows a (decode (encode s)) p := fun n hn => (h n hn).trans (encode_spec s n p).symm

end ResponseGames
