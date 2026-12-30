import ResponseGames.Coding

/-!
The elementary coding facts used to avoid invoking an external library
of computability theory. Unique entries of tables are assembled by the
explicit real-uniformization hypothesis.
-/
namespace ResponseGames

def pair (a b : Nat) := (a+b)*(a+b)+a

private theorem pair_lt {a b c d : Nat} (h : a+b < c+d) : pair a b < pair c d := by
  let s := a+b
  let t := c+d
  have e : s*s+a ≤ (s+1)*s := by
    rw [Nat.add_mul s 1 s,Nat.one_mul]
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  have l := Nat.mul_le_mul_right s (show s+1 ≤ t from h)
  have r := Nat.mul_lt_mul_of_pos_left (show s < t from h) (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
  exact Nat.lt_of_le_of_lt (Nat.le_trans e l) (Nat.lt_of_lt_of_le r (Nat.le_add_right _ _))

theorem pair_inj {a b c d : Nat} (e : pair a b = pair c d) : a = c ∧ b = d := by
  have h : a+b = c+d := Nat.le_antisymm
    (Nat.le_of_not_lt fun l => Nat.ne_of_lt (pair_lt l) e.symm)
    (Nat.le_of_not_lt fun l => Nat.ne_of_lt (pair_lt l) e)
  unfold pair at e
  rw [h] at e
  have hac := Nat.add_left_cancel e
  subst c
  exact ⟨rfl,Nat.add_left_cancel h⟩

def hist : Nat → Real → Nat
  | 0,_ => 0
  | n+1,p => pair (hist n p) (p n) + 1

theorem hist_congr {n : Nat} {p q : Real} (h : ∀ i, i < n → p i = q i) :
    hist n p = hist n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hist,hist,ih (fun i l => h i (Nat.lt_succ_of_lt l)),h n (Nat.lt_succ_self n)]

theorem hist_cut (n : Nat) (p : Real) : hist n (cut p n) = hist n p :=
  hist_congr (fun _ h => ite_eq_left h)

theorem hist_inj {n m : Nat} {p q : Real} (h : hist n p = hist m q) :
    n = m ∧ cut p n = cut q m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨rfl,by funext; simp [cut]⟩
    | succ m => exact (Nat.zero_ne_add_one _ h).elim
  | succ n ih =>
    cases m with
    | zero => exact (Nat.zero_ne_add_one _ h.symm).elim
    | succ m =>
      obtain ⟨hh,he⟩ := pair_inj (Nat.succ.inj h)
      obtain ⟨rfl,hc⟩ := ih hh
      refine ⟨rfl,?_⟩
      funext i
      by_cases hi : i < n+1
      · unfold cut
        rw [ite_eq_left hi,ite_eq_left hi]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|h'
        · have e := congrFun hc i
          unfold cut at e
          rwa [ite_eq_left h',ite_eq_left h'] at e
        · subst i; exact he
      · unfold cut; rw [ite_eq_right hi,ite_eq_right hi]

def decode (r : Real) : Strategy := fun n p => r (hist n p)

theorem codes_exist (u : UniformReal) (s : Strategy) :
    ∃ r, ∀ n p, decode r n (cut p n) = s n (cut p n) := by
  let R := fun i v => ∃ n p, hist n p = i ∧ s n (cut p n) = v
  obtain ⟨f,hf⟩ := selectCoded u natCode natCode R
  refine ⟨f,fun n p => ?_⟩
  unfold decode
  rw [hist_cut]
  obtain ⟨m,q,h,e⟩ := hf (hist n p) ⟨_,n,p,rfl,rfl⟩
  obtain ⟨rfl,eq⟩ := hist_inj h
  exact e.symm.trans (congrArg (s _) eq)

def column (i : Nat) (x : Real) : Real := fun j => x (pair i j)

theorem combine (u : UniformReal) (f : Nat → Real) : ∃ x, ∀ i, column i x = f i := by
  let R := fun n v => ∃ i j, pair i j = n ∧ f i j = v
  obtain ⟨x,hx⟩ := selectCoded u natCode natCode R
  refine ⟨x,fun i => ?_⟩
  funext j
  obtain ⟨a,b,h,e⟩ := hx (pair i j) ⟨_,i,j,rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := pair_inj h
  exact e.symm

end ResponseGames
