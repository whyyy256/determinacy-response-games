import ResponseGames.Countable

/-!
A version of the unfolded perfect set game. At each step I outputs
two digits and a yes/no question about the resulting first real.
II's answer must be correct for I to win. Thus replies on a winning
I strategy can be read back from that real. A winning II strategy
traps each possible first real at one of countably many questions.
-/
namespace ResponseGames

def question (x : Real) (k : Nat) : Prop := x (unpair k).1 = (unpair k).2

theorem question_ext {x y : Real} (h : ∀ k, question x k ↔ question y k) : x = y := by
  funext i
  have e := h (pair i (y i))
  unfold question at e
  rw [unpair_pair] at e
  exact e.mpr rfl

def bits (x : Real) : Real := fun k => if x (unpair k).1 = (unpair k).2 then 0 else 1

theorem bits_spec (x : Real) (k : Nat) : bits x k = 0 ↔ question x k := by
  unfold bits question
  split
  · exact ⟨fun _ => by assumption,fun _ => rfl⟩
  · exact ⟨fun e => (Nat.one_ne_zero e).elim,fun e => by contradiction⟩

namespace Split

def submit (i j k : Nat) := pair i (pair j k)
def value (p : Real) : Real := fun n => (unpair (first p n)).1
def witness (p : Real) : Real := fun n => (unpair (unpair (first p n)).2).1
def key (p : Real) : Real := fun n => (unpair (unpair (first p n)).2).2

def Objective (R : Real → Real → Prop) (p : Real) :=
  R (value p) (witness p) ∧ ∀ n, second p n = 0 ↔ question (value p) (key p n)

def answers (t : Strategy) (h i j k : Nat) := encode t (pair h (submit i j k) + 1)

def Trapped (t : Strategy) (h i j : Nat) (x : Real) :=
  ∀ k, ¬ (answers t h i j k = 0 ↔ question x k)

theorem trap_unique (ad : AD) {t h i j x y}
    (hx : Trapped t h i j x) (hy : Trapped t h i j y) : x = y := by
  apply question_ext
  intro k
  by_cases e : answers t h i j k = 0
  · have nx : ¬ question x k := fun u => hx k ⟨fun _ => u,fun _ => e⟩
    have ny : ¬ question y k := fun u => hy k ⟨fun _ => u,fun _ => e⟩
    exact ⟨fun z => (nx z).elim, fun z => (ny z).elim⟩
  · have qx := (em_of_ad ad (question x k)).resolve_right
      (fun z => hx k ⟨fun l => (e l).elim,fun r => (z r).elim⟩)
    have qy := (em_of_ad ad (question y k)).resolve_right
      (fun z => hy k ⟨fun l => (e l).elim,fun r => (z r).elim⟩)
    exact ⟨fun _ => qy,fun _ => qx⟩

theorem trap_exists (ad : AD) {R : Real → Real → Prop} {t : Strategy}
    (ht : ∀ p, Follows 1 t p → ¬ Objective R p) {x w} (hx : R x w) :
    ∃ h i j, Trapped t h i j x := by
  apply (em_of_ad ad _).resolve_right
  intro hn
  let ok := fun a k => answers t (unpair a).1 (x (unpair a).2) (w (unpair a).2) k = 0
    ↔ question x k
  obtain ⟨f,hf⟩ := choose_numbers ad ok
  have ho (h n : Nat) :
      answers t h (x n) (w n) (f (pair h n)) = 0 ↔ question x (f (pair h n)) := by
    have he : ∃ k, ok (pair h n) k := by
      apply (em_of_ad ad _).resolve_right
      intro he
      apply hn
      refine ⟨h,x n,w n,fun k hk => he ⟨k,?_⟩⟩
      simpa only [ok,unpair_pair] using hk
    simpa only [ok,unpair_pair] using hf _ he
  let u : Strategy := fun n r => if n%2 = 1 then t n r
    else submit (x (n/2)) (w (n/2)) (f (pair (hist n r) (n/2)))
  let p := run u
  have hp : Follows 1 t p := fun n hl => (run_spec u n).trans (ite_eq_left hl)
  let k := fun n => f (pair (hist (2*n) p) n)
  have hm (n) : first p n = submit (x n) (w n) (k n) := by
    change run u (2*n) = _
    rw [run_spec]
    unfold u
    rw [ite_eq_right (by simp),Nat.mul_div_cancel_left _ (by decide),hist_cut]
  have xv : value p = x := by funext n; simp only [value,hm,submit,unpair_pair]
  have wv : witness p = w := by funext n; simp only [witness,hm,submit,unpair_pair]
  have kv : key p = k := by funext n; simp only [key,hm,submit,unpair_pair]
  apply ht p hp
  rw [Objective,xv,wv,kv]
  refine ⟨hx,fun n => ?_⟩
  have eq : second p n = answers t (hist (2*n) p) (x n) (w n) (k n) := by
    unfold second
    rw [hp _ (by simp),← encode_spec t]
    unfold decode answers
    rw [hist_cut,hist]
    exact congrArg (encode t) (congrArg (fun v => pair (hist (2*n) p) v + 1) (hm n))
  rw [eq]
  exact ho _ _

theorem trapped_small (ad : AD) (t : Strategy) :
    Small (fun x => ∃ h i j, Trapped t h i j x) := by
  let R := fun a => Trapped t (unpair a).1 (unpair (unpair a).2).1 (unpair (unpair a).2).2
  obtain ⟨f,hf⟩ := countable_choice ad R
  refine ⟨f,?_⟩
  rintro x ⟨h,i,j,hx⟩
  refine ⟨pair h (pair i j),?_⟩
  have hr : R (pair h (pair i j)) x := by simpa only [R,unpair_pair] using hx
  exact trap_unique ad (hf _ ⟨_,hr⟩) hr

end Split

def Causal (f : Real → Real) := ∀ n y z, (∀ i, i < n → y i = z i) → f y n = f z n

/-- A parametrized subfamily. The independent challenge coordinate
will also give the uniform separation needed for the application. -/
structure Branches (R : Real → Real → Prop) where
  x : Real → Real
  w : Real → Real
  k : Real → Real
  mem : ∀ y, R (x y) (w y)
  ask : ∀ y n, y n = 0 ↔ question (x y) (k y n)
  keyPast : Causal k
  witnessPast : Causal w
  valuePast : Causal x

open Split in
theorem branches (ad : AD) (R : Real → Real → Prop)
    (large : ¬ Small (fun x => ∃ w, R x w)) : Nonempty (Branches R) := by
  rcases ad (Objective R) with ⟨s,hs⟩ | ⟨t,ht⟩
  · have h y := hs (against s y) (against_I s y)
    refine ⟨fun y => value (against s y),fun y => witness (against s y),
      fun y => key (against s y),fun y => (h y).1,?_,?_,?_,?_⟩
    · intro y n
      have e := (h y).2 n
      rwa [against_II] at e
    · intro n y z he
      change key _ _ = key _ _
      unfold key
      rw [causal_I s he]
    · intro n y z he
      change witness _ _ = witness _ _
      unfold witness
      rw [causal_I s he]
    · intro n y z he
      change value _ _ = value _ _
      unfold value
      rw [causal_I s he]
  · apply False.elim
    apply large
    apply (trapped_small ad t).sub
    rintro x ⟨w,hw⟩
    exact trap_exists ad ht hw

end ResponseGames
