import Std

/-!
Natural-number games. A strategy sees the turn number and the previous
moves, padded with zeros. Values at other arguments have no effect.
-/
namespace ResponseGames

abbrev Real := Nat → Nat
abbrev Strategy := Nat → Real → Nat

def cut (p : Real) (n : Nat) : Real := fun i => if i < n then p i else 0

def run (s : Strategy) (n : Nat) : Nat :=
  s n fun i => if _h : i < n then run s i else 0
termination_by n

theorem run_spec (s : Strategy) (n : Nat) : run s n = s n (cut (run s) n) := by
  rw [run]
  unfold cut
  simp

def Follows (k : Nat) (s : Strategy) (p : Real) : Prop :=
  ∀ n, n % 2 = k → p n = s n (cut p n)

def Determined (A : Real → Prop) : Prop :=
  (∃ s, ∀ p, Follows 0 s p → A p) ∨
  (∃ t, ∀ p, Follows 1 t p → ¬ A p)

def AD : Prop := ∀ A, Determined A

theorem em_of_ad (ad : AD) (P : Prop) : P ∨ ¬P := by
  rcases ad (fun _ => P) with ⟨s,h⟩ | ⟨s,h⟩
  · exact .inl (h (run s) (fun n _ => run_spec s n))
  · exact .inr (h (run s) (fun n _ => run_spec s n))

def first (p : Real) : Real := fun i => p (2*i)
def second (p : Real) : Real := fun i => p (2*i+1)
def weave (x y : Real) : Real := fun n => if n % 2 = 0 then x (n/2) else y (n/2)

@[simp] theorem first_weave (x y : Real) : first (weave x y) = x := by
  funext n
  simp [first, weave]

theorem half_odd (n : Nat) : (2*n+1)/2 = n := by
  have e := Nat.div_add_mod (2*n+1) 2
  rw [show (2*n+1)%2 = 1 by simp] at e
  exact Nat.mul_left_cancel (by decide : 0 < 2) (Nat.add_right_cancel e)

@[simp] theorem second_weave (x y : Real) : second (weave x y) = y := by
  funext n
  simp [second, weave, half_odd n]

def against (s : Strategy) (y : Real) : Real :=
  run fun n p => if n % 2 = 0 then s n p else y (n/2)

theorem against_I (s : Strategy) (y : Real) : Follows 0 s (against s y) := by
  intro n hn
  unfold against
  rw [run_spec, ite_eq_left hn]

@[simp] theorem against_II (s : Strategy) (y : Real) : second (against s y) = y := by
  funext n
  unfold second against
  rw [run_spec, ite_eq_right (by simp), half_odd n]

def script (x : Real) : Strategy := fun n _ => x (n/2)

theorem scripted_II (x y : Real) : Follows 1 (script y) (weave x y) := by
  intro n hn
  exact ite_eq_right (by simp [hn] : n%2 ≠ 0)

theorem play_II (t : Strategy) (x : Real) :
    ∃ p, Follows 1 t p ∧ first p = x := by
  refine ⟨run (fun n p => if n%2 = 1 then t n p else x (n/2)), ?_, ?_⟩
  · intro n hn
    rw [run_spec, ite_eq_left hn]
  · funext n
    unfold first
    rw [run_spec, ite_eq_right (by simp), Nat.mul_div_cancel_left n (by decide : 2 > 0)]

theorem even_index {i : Nat} (h : i%2 = 0) : 2*(i/2) = i := by
  simpa [h] using Nat.div_add_mod i 2

theorem odd_index {i : Nat} (h : i%2 = 1) : 2*(i/2)+1 = i := by
  simpa [h] using Nat.div_add_mod i 2

theorem ext_play {p q : Real} (h : first p = first q) (g : second p = second q) :
    p = q := by
  funext i
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · have e := congrFun h (i/2)
    simpa [first, even_index hi] using e
  · have e := congrFun g (i/2)
    simpa [second, odd_index hi] using e

theorem byEarlier {P : Nat → Prop} (step : ∀ n, (∀ i, i < n → P i) → P n) :
    ∀ n, P n := by
  have all : ∀ n i, i < n → P i := by
    intro n
    induction n with
    | zero => exact fun i h => (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      intro i h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h'|h'
      · exact ih i h'
      · subst i; exact step _ ih
  exact fun n => step n (all n)

theorem against_eq {s : Strategy} {p : Real} (h : Follows 0 s p) :
    against s (second p) = p := by
  funext i
  induction i using byEarlier with
  | step n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · rw [against_I s _ n hn, h n hn]
      have he : cut (against s (second p)) n = cut p n := by
        funext m
        unfold cut
        split
        · exact ih m (by assumption)
        · rfl
      rw [he]
    · have e := congrFun (against_II s (second p)) (n/2)
      simpa [second, odd_index hn] using e

end ResponseGames
