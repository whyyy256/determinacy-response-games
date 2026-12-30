import ResponseGames.Tower
import ResponseGames.Separation

/-!
Simultaneous winning strategies for games admitting a countable
library of possible output streams. Here we construct a consistent
table closed under a single, explicit rule of extension.
-/
namespace ResponseGames.Dispatch
open Tower

abbrev Payoff := Real → Real → Prop
abbrev Rule := Real → Real
abbrev Table := Rel Payoff Rule

def Online (f : Rule) := ∀ x y n, Through x y n → f x n = f y n
def Wins (A : Payoff) (f : Rule) := Online f ∧ ∀ x, A x (f x)
def Has (D : Table) (A : Payoff) := ∃ f, D A f

structure Sound (D : Table) : Prop where
  valid : ∀ A f, D A f → Wins A f
  unique : ∀ A f g, D A f → D A g → f = g

theorem union_sound (U : Table → Prop) (ch : Chain U) (h : ∀ D, U D → Sound D) :
    Sound (join U) := by
  constructor
  · rintro A f ⟨D,hd,hf⟩
    exact (h D hd).valid _ _ hf
  · rintro A f g ⟨D,hd,hf⟩ ⟨E,he,hg⟩
    rcases ch _ _ hd he with l|l
    · exact (h E he).unique _ _ _ (l _ _ hf) hg
    · exact (h D hd).unique _ _ _ hf (l _ _ hg)

/-- Digits below m have already been played according to c, and
the input is known through digit m. Outside this cylinder there
is no requirement. -/
def resume (A : Payoff) (x c : Real) (m : Nat) : Payoff :=
  fun u v => Through u x m → A u v ∧ ∀ i, i < m → v i = c i

theorem resume_eq {x y : Real} {n : Nat} (h : Through x y n) (A : Payoff) (c : Real)
    {m : Nat} (l : m ≤ n) : resume A x c m = resume A y c m := by
  have e (u) : Through u x m = Through u y m := by
    apply propext
    exact ⟨fun hx i hi => (hx i hi).trans (h i (Nat.le_trans hi l)),
      fun hy i hi => (hy i hi).trans (h i (Nat.le_trans hi l)).symm⟩
  funext u v
  unfold resume
  rw [e u]

variable (dec : Tests)

noncomputable def read (D : Table) (A : Payoff) : Rule := fun x n =>
  Least.pick dec (fun k => ∃ f, D A f ∧ f x n = k)

theorem read_eq {D : Table} (hd : Sound D) {A f} (hf : D A f) : read dec D A = f := by
  funext x n
  let P := fun k => ∃ g, D A g ∧ g x n = k
  obtain ⟨g,hg,he⟩ := (Least.spec dec (P := P) ⟨_,f,hf,rfl⟩).1
  have e := hd.unique _ _ _ hf hg
  subst g
  exact he.symm

def Ready (D : Table) (A : Payoff) (c : Real) :=
  ∀ x, A x c ∨ ∃ m, Has D (resume A x c m)

def Active (D : Table) (A : Payoff) (c x : Real) (n m : Nat) :=
  m ≤ n ∧ Has D (resume A x c m)

noncomputable def dispatch (D : Table) (A : Payoff) (c : Real) : Rule := fun x n =>
  let P := Active D A c x n
  @ite Nat (∃ m, P m) (dec _) (read dec D (resume A x c (Least.pick dec P)) x n) (c n)

theorem online_dispatch {D : Table} (hd : Sound D) (A : Payoff) (c : Real) :
    Online (dispatch dec D A c) := by
  intro x y n h
  have e : Active D A c x n = Active D A c y n := by
    funext m
    apply propext
    unfold Active
    constructor
    · rintro ⟨l,r⟩
      exact ⟨l,by rwa [← resume_eq h A c l]⟩
    · rintro ⟨l,r⟩
      exact ⟨l,by rwa [resume_eq h A c l]⟩
  unfold dispatch
  simp only [e]
  rcases dec.em (∃ m, Active D A c y n m) with ha|ha
  · rw [ite_eq_left ha,ite_eq_left ha]
    obtain ⟨l,f,hf⟩ := (Least.spec dec ha).1
    rw [resume_eq h A c l,read_eq dec hd hf]
    exact (hd.valid _ _ hf).1 _ _ _ h
  · rw [ite_eq_right ha,ite_eq_right ha]

theorem dispatch_at {D : Table} (hd : Sound D) {A : Payoff} {c x : Real}
    (hc : A x c ∨ ∃ m, Has D (resume A x c m)) : A x (dispatch dec D A c x) := by
  let P := fun m => Has D (resume A x c m)
  rcases dec.em (∃ m, P m) with h|h
  · let m := Least.pick dec P
    obtain ⟨⟨f,hf⟩,min⟩ := Least.spec dec h
    obtain ⟨win,pre⟩ := (hd.valid _ _ hf).2 x (fun _ _ => rfl)
    have e : dispatch dec D A c x = f x := by
      funext n
      unfold dispatch
      rcases Nat.lt_or_ge n m with lt|le
      · have hnone : ¬ ∃ j, Active D A c x n j := by
          rintro ⟨j,l,hj⟩
          exact Nat.not_le_of_gt lt (Nat.le_trans (min j hj) l)
        rw [ite_eq_right hnone]
        exact (pre n lt).symm
      · have hm : Active D A c x n m := ⟨le,f,hf⟩
        have hex := Exists.intro m hm
        obtain ⟨⟨_,hj⟩,lo⟩ := Least.spec dec hex
        have eq : Least.pick dec (Active D A c x n) = m :=
          Nat.le_antisymm (lo m hm) (min _ hj)
        rw [ite_eq_left hex,eq,read_eq dec hd hf]
    rwa [e]
  · have e : dispatch dec D A c x = c := by
      funext n
      exact ite_eq_right (fun ⟨j,_,hj⟩ => h ⟨j,hj⟩)
    rw [e]
    exact hc.resolve_right h

theorem dispatch_wins {D : Table} (hd : Sound D) {A : Payoff} {c : Real}
    (hc : Ready D A c) : Wins A (dispatch dec D A c) :=
  ⟨online_dispatch dec hd _ _,fun x => dispatch_at dec hd (hc x)⟩

variable (lib : Nat → Real)

/-- Do not revise old entries. For a new game, use the least
ready script and the earliest available handoff. -/
noncomputable def grow (D : Table) : Table := fun A f =>
  D A f ∨ (¬ Has D A ∧ ∃ i, Ready D A (lib i) ∧
    (∀ j, Ready D A (lib j) → i ≤ j) ∧ f = dispatch dec D A (lib i))

theorem sound_grow (D : Table) (hd : Sound D) : Sound (grow dec lib D) := by
  constructor
  · rintro A f (hf|⟨_,i,h,_,rfl⟩)
    · exact hd.valid _ _ hf
    · exact dispatch_wins dec hd h
  · rintro A f g (hf|⟨nf,i,hi,mi,rfl⟩) (hg|⟨ng,j,hj,mj,rfl⟩)
    · exact hd.unique _ _ _ hf hg
    · exact (ng ⟨_,hf⟩).elim
    · exact (nf ⟨_,hg⟩).elim
    · rw [Nat.le_antisymm (mi j hj) (mj i hi)]

def Complete (D : Table) := ∀ A i, Ready D A (lib i) → Has D A

theorem table_exists (dec : Tests) (lib : Nat → Real) : ∃ D, Sound D ∧ Complete lib D := by
  obtain ⟨D,hd,fix⟩ := maximal (grow dec lib) dec.em (fun _ _ _ h => .inl h)
    Sound (sound_grow dec lib) union_sound
  refine ⟨D,hd,fun A i hi => ?_⟩
  rcases dec.em (Has D A) with h|h
  · exact h
  · obtain ⟨ok,lo⟩ := Least.spec dec (P := fun j => Ready D A (lib j)) ⟨i,hi⟩
    exact ⟨_,fix _ _ (.inr ⟨h,_,ok,lo,rfl⟩)⟩

end ResponseGames.Dispatch
