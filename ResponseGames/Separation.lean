import ResponseGames.Comparison
import ResponseGames.Protocol

namespace ResponseGames

/-- Agreement up to and including the current input digit. -/
def Through (x y : Real) (n : Nat) := ∀ i, i ≤ n → x i = y i

theorem causal_II {t p q} (hp : Follows 1 t p) (hq : Follows 1 t q)
    {n : Nat} (h : Through (first p) (first q) n) : second p n = second q n := by
  have earlier : ∀ j, j ≤ 2*n+1 → p j = q j := by
    apply byEarlier
    intro j ih hj
    rcases Nat.mod_two_eq_zero_or_one j with h0|h1
    · have e := even_index h0
      have l : j/2 ≤ n := by
        apply Nat.le_of_not_lt
        intro lt
        have e' := Nat.mul_le_mul_left 2 (show n+1 ≤ j/2 from lt)
        rw [Nat.mul_add,Nat.mul_one,e] at e'
        exact (Nat.not_lt_of_ge (Nat.le_trans e' hj)) (Nat.lt_succ_self _)
      have he := h _ l
      unfold first at he
      rwa [e] at he
    · rw [hp j h1,hq j h1]
      rw [cut_congr (p := p) (q := q)
        (fun k hk => ih k hk (Nat.le_trans (Nat.le_of_lt hk) hj))]
  exact earlier _ (Nat.le_refl _)

theorem second_unique {t p q} (hp : Follows 1 t p) (hq : Follows 1 t q)
    (e : first p = first q) : second p = second q := by
  funext n
  exact causal_II hp hq (fun i _ => congrFun e i)

/-- A perfect family with its first binary choice split off. -/
structure Forked (H : Real → Family → Prop) where
  base : Real
  root : Family
  val : Real → Real
  data : Real → Family
  index : Nat
  root_ok : H base root
  data_ok : ∀ w, H (val w) (data w)
  separate : ∀ w, val w index ≠ base index
  unique : ∀ u v, val u = val v → u = v

def headOne : Real := fun _ => 1
def headZero (w : Real) : Real
  | 0 => 0
  | n+1 => bits w n

theorem forked_exists (ad : AD) (H : Real → Family → Prop)
    (large : ¬ Small (fun x => ∃ A, H x A)) : Nonempty (Forked H) := by
  obtain ⟨A,⟨b⟩⟩ := set_branches ad H large
  let k := b.k headOne 0
  refine ⟨b.x headOne,Comparison.image A (b.w headOne),fun w => b.x (headZero w),
    fun w => Comparison.image A (b.w (headZero w)), (unpair k).1,
    b.mem _,fun _ => b.mem _,?_,?_⟩
  · intro w he
    have hk : b.k (headZero w) 0 = k :=
      b.keyPast 0 _ _ (fun _ l => (Nat.not_lt_zero _ l).elim)
    have h := (b.ask (headZero w) 0).mp rfl
    rw [hk] at h
    exact Nat.one_ne_zero ((b.ask headOne 0).mpr (he.symm.trans h))
  · intro u v he
    have eq (n : Nat) : headZero u n = headZero v n := by
      induction n using byEarlier with
      | step n ih =>
        have hk := b.keyPast n _ _ ih
        have iff := b.ask (headZero u) n
        rw [he,hk,← b.ask (headZero v) n] at iff
        cases n with
        | zero => rfl
        | succ n =>
          change bits u n = 0 ↔ bits v n = 0 at iff
          change bits u n = bits v n
          rw [bits_spec,bits_spec] at iff
          unfold bits
          unfold question at iff
          by_cases h : u (unpair n).1 = (unpair n).2
          · rw [ite_eq_left h,ite_eq_left (iff.mp h)]
          · rw [ite_eq_right h,ite_eq_right (fun e => h (iff.mpr e))]
    apply question_ext
    intro i
    rw [← bits_spec,← bits_spec]
    have e : bits u i = bits v i := eq (i+1)
    rw [e]

def after (n : Nat) (x : Real) : Real := fun i => x (n+1+i)
def splice (n : Nat) (x w : Real) : Real := fun i =>
  if i ≤ n then x i else w (i-(n+1))

theorem through_splice (n : Nat) (x w : Real) : Through (splice n x w) x n :=
  fun _ h => ite_eq_left h

theorem after_splice (n : Nat) (x w : Real) : after n (splice n x w) = w := by
  funext i
  unfold after splice
  rw [ite_eq_right (Nat.not_le_of_gt (Nat.lt_add_right i (Nat.lt_succ_self n))),
    Nat.add_sub_cancel_left]

end ResponseGames
