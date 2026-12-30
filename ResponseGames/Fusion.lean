import ResponseGames.Perfect

/-!
Avoid two lists at once. No linear comparison on an uncountable set
of reals can have all its lower sections countable, even if the
enumerations of these sections are initially given only pointwise.
-/
namespace ResponseGames
namespace Fusion

def Agrees (n : Nat) (x y : Real) := ∀ i, i < n → x i = y i

structure Stage where
  len : Nat
  left : Real
  right : Real

def Stage.Ext (s t : Stage) : Prop :=
  s.len ≤ t.len ∧ Agrees s.len s.left t.left ∧ Agrees s.len s.right t.right

theorem Stage.chain {s t u : Stage} (a : s.Ext t) (b : t.Ext u) : s.Ext u := by
  exact ⟨Nat.le_trans a.1 b.1,fun i hi =>
    (a.2.1 i hi).trans (b.2.1 i (Nat.lt_of_lt_of_le hi a.1)),
    fun i hi => (a.2.2 i hi).trans (b.2.2 i (Nat.lt_of_lt_of_le hi a.1))⟩

def Stage.swap (s : Stage) : Stage := ⟨s.len,s.right,s.left⟩

theorem Stage.mirror {s t : Stage} (h : s.Ext t) : s.swap.Ext t.swap :=
  ⟨h.1,h.2.2,h.2.1⟩

variable {R : Real → Real → Prop} (b : Branches R)

/-- Change one fresh answer on the left and freeze enough digits
on the right to preserve the other enumeration's relevant digit. -/
def next (i : Nat) (s : Stage) : Stage :=
  let k := b.k s.left s.len
  let j := pair i (unpair k).1
  let a := if b.w s.right j = (unpair k).2 then 1 else 0
  ⟨s.len + j + 1,fun m => if m = s.len then a else s.left m,s.right⟩

theorem extends_next (i : Nat) (s : Stage) : s.Ext (next b i s) := by
  refine ⟨Nat.le_succ_of_le (Nat.le_add_right _ _),?_,fun _ _ => rfl⟩
  intro m hm
  exact (ite_eq_right (Nat.ne_of_lt hm)).symm

theorem avoid (i : Nat) (s t : Stage) (h : (next b i s).Ext t) :
    b.x t.left ≠ column i (b.w t.right) := by
  intro e
  let k := b.k s.left s.len
  let j := pair i (unpair k).1
  have kl : b.k t.left s.len = k :=
    (b.keyPast _ _ _ (Stage.chain (extends_next b i s) h).2.1).symm
  have jr : b.w t.right j = b.w s.right j := by
    apply b.witnessPast
    intro l hl
    exact (h.2.2 l (Nat.lt_trans hl (Nat.lt_succ_of_le (Nat.le_add_left j s.len)))).symm
  have ans : (if b.w s.right j = (unpair k).2 then 1 else 0) = t.left s.len := by
    have a := h.2.1 s.len (Nat.lt_succ_of_le (Nat.le_add_right s.len j))
    simpa only [next,ite_true] using a
  have q := b.ask t.left s.len
  rw [kl,e,← ans] at q
  change _ ↔ b.w t.right j = (unpair k).2 at q
  rw [jr] at q
  split at q
  next he => exact Nat.one_ne_zero (q.mpr he)
  next hn => exact hn (q.mp rfl)

def stages : Nat → Stage
  | 0 => ⟨0,zeros,zeros⟩
  | i+1 =>
    let s := next b i (stages i)
    (next b i s.swap).swap

theorem adjacent (i : Nat) : (stages b i).Ext (stages b (i+1)) :=
  Stage.chain (extends_next b i _) (Stage.mirror (extends_next b i (next b i (stages b i)).swap))

theorem chain {i j : Nat} (h : i ≤ j) : (stages b i).Ext (stages b j) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  induction m with
  | zero => exact ⟨Nat.le_refl _,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ m ih => exact Stage.chain (ih (Nat.le_add_right _ _)) (adjacent b _)

theorem cross :
    ∃ y z, (∀ i, b.x y ≠ column i (b.w z)) ∧ (∀ i, b.x z ≠ column i (b.w y)) := by
  have grows (i : Nat) : i ≤ (stages b i).len := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := (extends_next b i (next b i (stages b i)).swap).1
      exact Nat.le_trans (Nat.succ_le_succ (Nat.le_trans ih (Nat.le_add_right _ _))) h
  -- Read at a stage guaranteed to have frozen this coordinate.
  let left := fun n => (stages b (n+1)).left n
  let right := fun n => (stages b (n+1)).right n
  have endstage (i : Nat) :
      (stages b i).Ext ⟨(stages b i).len,left,right⟩ := by
    refine ⟨Nat.le_refl _,?_,?_⟩
    · intro n hn
      rcases Nat.le_total i (n+1) with he|he
      · exact (chain b he).2.1 n hn
      · exact ((chain b he).2.1 n (grows (n+1))).symm
    · intro n hn
      rcases Nat.le_total i (n+1) with he|he
      · exact (chain b he).2.2 n hn
      · exact ((chain b he).2.2 n (grows (n+1))).symm
  refine ⟨left,right,fun i => ?_,fun i => ?_⟩
  · have h := Stage.mirror (extends_next b i (next b i (stages b i)).swap)
    exact avoid b i (stages b i) _ (Stage.chain h (endstage (i+1)))
  · exact avoid b i (next b i (stages b i)).swap _ (Stage.mirror (endstage (i+1)))

end Fusion

/-- No transitivity assumption on the comparison is needed. -/
theorem small_lower_sections (ad : AD) (A : Family) (L : Real → Real → Prop)
    (total : ∀ x y, A x → A y → L x y ∨ L y x)
    (small : ∀ x, A x → Small (fun y => A y ∧ L y x)) : Small A := by
  let R := fun x w => A x ∧ ∀ y, A y → L y x → ∃ i, column i w = y
  have cover (x) (hx : A x) : ∃ w, R x w := by
    obtain ⟨f,hf⟩ := small x hx
    refine ⟨fun k => f (unpair k).1 (unpair k).2,hx,?_⟩
    intro y hy l
    obtain ⟨i,rfl⟩ := hf y ⟨hy,l⟩
    exact ⟨i,by funext; simp [column]⟩
  apply (em_of_ad ad _).resolve_right
  intro hn
  obtain ⟨b⟩ := branches ad R (fun h => hn (h.sub cover))
  obtain ⟨y,z,h1,h2⟩ := Fusion.cross b
  obtain ⟨hy,ey⟩ := b.mem y
  obtain ⟨hz,ez⟩ := b.mem z
  rcases total _ _ hy hz with l|l
  · obtain ⟨i,e⟩ := ez _ hy l
    exact h1 i e.symm
  · obtain ⟨i,e⟩ := ey _ hz l
    exact h2 i e.symm

end ResponseGames
