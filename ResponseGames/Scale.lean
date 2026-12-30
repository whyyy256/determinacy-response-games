import ResponseGames.Intrinsic
import ResponseGames.Countable

namespace ResponseGames

/-- The two properties of a scale needed for uniformization. On each
fiber, every nonempty subset has a minimum for each norm. If points
of a fiber converge and each norm stabilizes, the limit is in the fiber.
Ties are expressed by the symmetric part of the comparison. -/
structure FiberScale (R : Real → Real → Prop) where
  le : Real → Nat → Real → Real → Prop
  min : ∀ x n (A : Family), (∀ y, A y → R x y) → InhabitedSet A →
    ∃ y, A y ∧ ∀ z, A z → le x n y z
  closed : ∀ x (w : Nat → Real) (y : Real), (∀ n, R x (w n)) →
    (∀ i n, i ≤ n → w n i = y i) →
    (∀ i m n, i ≤ m → i ≤ n → le x i (w m) (w n)) → R x y

namespace FiberScale
variable {R : Real → Real → Prop} (s : FiberScale R) (dec : Tests)

def best (x : Real) (n : Nat) (A : Family) : Family :=
  fun y => A y ∧ ∀ z, A z → s.le x n y z

noncomputable def digit (n : Nat) (A : Family) :=
  Least.pick dec (fun d => ∃ y, A y ∧ y n = d)

noncomputable def stage (x : Real) : Nat → Family
  | 0 => R x
  | n+1 =>
    let B := s.best x n (stage x n)
    fun y => B y ∧ y n = digit dec n B

noncomputable def uniform (x : Real) : Real :=
  fun n => digit dec n (s.best x n (s.stage dec x n))

theorem nested (x : Real) {m n} (h : m ≤ n) {y} (hy : s.stage dec x n y) :
    s.stage dec x m y := by
  induction h with
  | refl => exact hy
  | step _ ih =>
    rw [stage] at hy
    exact ih hy.1.1

theorem member (x : Real) {n y} (hy : s.stage dec x n y) : R x y :=
  s.nested dec x (Nat.zero_le _) hy

theorem inhabited {x} (h : InhabitedSet (R x)) (n) :
    InhabitedSet (s.stage dec x n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨y,hy⟩ := s.min x n _ (fun _ he => s.member dec x he) ih
    let B := s.best x n (s.stage dec x n)
    obtain ⟨z,hz,e⟩ := (Least.spec dec (P := fun d => ∃ w, B w ∧ w n = d)
      ⟨_,y,hy,rfl⟩).1
    exact ⟨z,hz,e⟩

theorem spec (ad : AD) (x : Real) (h : InhabitedSet (R x)) :
    R x (s.uniform dec x) := by
  obtain ⟨w,hw⟩ := countable_choice ad (fun n => s.stage dec x (n+1))
  have inStage (i n) (l : i ≤ n) : s.stage dec x (i+1) (w n) :=
    s.nested dec x (Nat.succ_le_succ l) (hw _ (s.inhabited dec h _))
  apply s.closed x w
  · exact fun n => s.member dec _ (inStage n n (Nat.le_refl n))
  · intro i n hi
    have he := inStage i n hi
    rw [stage] at he
    exact he.2
  · intro i m n hm hn
    have he := inStage i m hm
    have hf := inStage i n hn
    rw [stage] at he hf
    exact he.1.2 _ hf.1.1

end FiberScale

theorem Tree.no_scale (dec : Tests) (ad : AD) {T : Tree} (h : T.ProjectsBoth) :
    ¬ Nonempty (FiberScale T.instructions) := by
  rintro ⟨s⟩
  obtain ⟨total,bad⟩ := Tree.intrinsic dec ad h
  exact bad ⟨s.uniform dec,fun x => s.spec dec ad x (total x)⟩

end ResponseGames
