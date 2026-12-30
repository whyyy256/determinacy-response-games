import ResponseGames.Online
import ResponseGames.Escape

/-! Adapt the dispatch construction to a varying collection of
strategies, using a given choice operation on its nonempty subfamilies.
A list is needed only in the completeness proof for an individual rule. -/
namespace ResponseGames.Template
open Dispatch Tower

def template (v : Real) : Rule := asRule (decode v)
def ReadyFor (D : Table) (A : Payoff) (v : Real) :=
  ∀ x, A x (template v x) ∨ ∃ m, Has D (resume A x (template v x) m)

theorem resume_same (v : Real) {x y : Real} {n : Nat} (h : Through x y n)
    (A : Payoff) {m : Nat} (l : m ≤ n) :
    resume A x (template v x) m = resume A y (template v y) m := by
  rw [resume_eq h A _ l]
  have e (i) (hi : i < m) : template v x i = template v y i :=
    asRule_online _ _ _ _ (fun j hj => h j (Nat.le_trans hj (Nat.le_trans (Nat.le_of_lt hi) l)))
  funext u w
  unfold resume
  apply propext
  exact ⟨fun f h' => ⟨(f h').1,fun i hi => ((f h').2 i hi).trans (e i hi)⟩,
    fun f h' => ⟨(f h').1,fun i hi => ((f h').2 i hi).trans (e i hi).symm⟩⟩

variable (dec : Tests)

noncomputable def route (D : Table) (A : Payoff) (v : Real) : Rule :=
  fun x => dispatch dec D A (template v x) x

theorem online {D : Table} (hd : Sound D) (A : Payoff) (v : Real) :
    Online (route dec D A v) := by
  intro x y n h
  have e : Active D A (template v x) x n = Active D A (template v y) y n := by
    funext m
    apply propext
    unfold Active
    constructor
    · rintro ⟨l,r⟩
      exact ⟨l,by rwa [← resume_same v h A l]⟩
    · rintro ⟨l,r⟩
      exact ⟨l,by rwa [resume_same v h A l]⟩
  unfold route dispatch
  simp only [e]
  rcases dec.em (∃ m, Active D A (template v y) y n m) with ha|ha
  · rw [ite_eq_left ha,ite_eq_left ha]
    obtain ⟨l,f,hf⟩ := (Least.spec dec ha).1
    rw [resume_same v h A l,read_eq dec hd hf]
    exact (hd.valid _ _ hf).1 _ _ _ h
  · rw [ite_eq_right ha,ite_eq_right ha]
    exact asRule_online _ _ _ _ h

theorem wins {D : Table} (hd : Sound D) {A : Payoff} {v : Real}
    (hc : ReadyFor D A v) : Wins A (route dec D A v) := by
  refine ⟨online dec hd _ _,?_⟩
  intro x
  let c := template v x
  change A x (dispatch dec D A c x)
  exact dispatch_at dec hd (hc x)

/-- An operation picking from every inhabited subset of C. -/
def Chooses (C : Family) (pick : Family → Real) :=
  ∀ S : Family, (∃ y, C y ∧ S y) → C (pick S) ∧ S (pick S)

theorem listed (ad : AD) {C : Family} {pick} (sel : Chooses C pick) : Small C := by
  obtain ⟨A,hA,h⟩ := no_escape ad (fun A => pick (fun y => ¬ A y))
  apply hA.sub
  intro x hx
  exact (em_of_ad ad _).resolve_right (fun e => (sel (fun y => ¬ A y) ⟨x,hx,e⟩).2 h)

variable (C : Family) (pick : Family → Real)

noncomputable def grow (D : Table) : Table := fun A f =>
  D A f ∨ (¬ Has D A ∧ (∃ v, C v ∧ ReadyFor D A v) ∧
    f = route dec D A (pick (ReadyFor D A)))

theorem sound_grow (sel : Chooses C pick) (D : Table) (hd : Sound D) :
    Sound (grow dec C pick D) := by
  constructor
  · rintro A f (hf|⟨_,h,rfl⟩)
    · exact hd.valid _ _ hf
    · exact wins dec hd (sel _ h).2
  · rintro A f g (hf|⟨nf,_,rfl⟩) (hg|⟨ng,_,rfl⟩)
    · exact hd.unique _ _ _ hf hg
    · exact (ng ⟨_,hf⟩).elim
    · exact (nf ⟨_,hg⟩).elim
    · rfl

noncomputable def full : Table := join (Stage (grow dec C pick))

def CompleteFor (lib : Nat → Real) (D : Table) :=
  ∀ A i, ReadyFor D A (lib i) → Has D A

theorem sound (sel : Chooses C pick) : Sound (full dec C pick) := by
  let F := grow dec C pick
  have all {D} (hd : Stage F D) : Sound D := by
    induction hd with
    | step _ ih => exact sound_grow dec C pick sel _ ih
    | limit U h ih =>
      exact union_sound U (fun a b e f => stages_chain F dec.em
        (fun _ _ _ k => .inl k) a b (h a e) (h b f)) ih
  exact all (.limit _ (fun _ h => h))

theorem complete (lib : Nat → Real) (h : ∀ i, C (lib i)) :
    CompleteFor lib (full dec C pick) := by
  intro A i hi
  rcases dec.em (Has (full dec C pick) A) with e|e
  · exact e
  · have top : Stage (grow dec C pick) (full dec C pick) := .limit _ (fun _ h => h)
    exact ⟨_,_,.step top,.inr ⟨e,⟨lib i,h i,hi⟩,rfl⟩⟩

end ResponseGames.Template
