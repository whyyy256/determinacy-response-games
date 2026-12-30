import ResponseGames.Template

namespace ResponseGames.Template
open Dispatch

variable {D : Table} {A : Payoff} {f : Rule} {lib : Nat → Real}

def Avoids (f : Rule) (v : Real) (p : Prefix) :=
  ∃ j, j < p.1 ∧ f p.2 j ≠ template v p.2 j

def ImprovesOn (D : Table) (A : Payoff) (f : Rule) (v : Real) (p q : Prefix) :=
  Extends p q ∧ ¬ Has D (localGame A f q) ∧ Avoids f v q

theorem advance (dec : Tests) (hc : CompleteFor lib D) (hf : Wins A f)
    (p : Prefix) (hn : ¬ Has D (localGame A f p)) (i : Nat) :
    ∃ q, ImprovesOn D A f (lib i) p q := by
  let t := template (lib i)
  have ht : Online t := asRule_online _
  rcases dec.em (Avoids f (lib i) p) with he|he
  · exact ⟨p,⟨Nat.le_refl _,fun _ _ => rfl⟩,hn,he⟩
  have ex : ∃ x, ¬ (localGame A f p x (t x) ∨
      ∃ m, Has D (resume (localGame A f p) x (t x) m)) := by
    apply (dec.em _).resolve_right
    intro h
    exact hn (hc _ i (fun x => (dec.em _).resolve_right (fun e => h ⟨x,e⟩)))
  obtain ⟨x,hx⟩ := ex
  have pre : ∀ j, j < p.1 → x j = p.2 j :=
    (dec.em _).resolve_right (fun h => hx (.inl (fun h' => (h h').elim)))
  have old (k) (hk : k < p.1) : f p.2 k = t x k := by
    have e : f p.2 k = t p.2 k :=
      (dec.em _).resolve_right (fun z => he ⟨k,hk,z⟩)
    exact e.trans (ht x p.2 k (fun j l => pre _ (Nat.lt_of_le_of_lt l hk))).symm
  have diff : ∃ j, f x j ≠ t x j := by
    apply (dec.em _).resolve_right
    intro h
    have eq : f x = t x := funext fun j => (dec.em _).resolve_right (fun z => h ⟨j,z⟩)
    exact hx (.inl (fun _ => ⟨by rw [← eq]; exact hf.2 _,
      fun j hj => (old j (Nat.lt_of_succ_lt hj)).symm⟩))
  let m := Least.pick dec (fun j => f x j ≠ t x j)
  obtain ⟨hm,low⟩ := Least.spec dec diff
  have l : p.1 ≤ m := by
    apply Nat.le_of_not_lt
    intro lt
    have e := hf.1 x p.2 m (fun j hj => pre _ (Nat.lt_of_le_of_lt hj lt))
    exact hm (e.trans (old m lt))
  have eq (j) (hj : j < m) : f x j = t x j :=
    (dec.em _).resolve_right (fun e => Nat.not_le_of_gt hj (low _ e))
  refine ⟨(m+1,x),⟨Nat.le_succ_of_le l,fun j hj => (pre j hj).symm⟩,?_,
    m,Nat.lt_succ_self _,hm⟩
  intro has
  exact hx (.inr ⟨m,by rw [resume_local pre old l eq]; exact has⟩)

theorem coded (dec : Tests) (hc : CompleteFor lib D) (hf : Wins A f)
    (p : Prefix) (hn : ¬ Has D (localGame A f p)) (i : Nat) :
    ∃ k, ImprovesOn D A f (lib i) p (unpack k) := by
  obtain ⟨q,hq,nq,j,hj,e⟩ := advance dec hc hf p hn i
  refine ⟨hist q.1 q.2,?_⟩
  rw [unpack,unhist_hist _ _ _ (hist_bound _ _)]
  have ext : Extends q (q.1,cut q.2 q.1) :=
    ⟨Nat.le_refl _,fun _ h => ite_eq_left h |>.symm⟩
  refine ⟨⟨hq.1,fun k h => (hq.2 k h).trans (ext.2 k (Nat.lt_of_lt_of_le h hq.1))⟩,
    by rwa [local_cut A hf.1 q],j,hj,?_⟩
  exact fun he => e (((online_prefix hf.1 ext hj).trans he).trans
    (online_prefix (asRule_online (decode (lib i))) ext hj).symm)

theorem recorded (dec : Tests) (hc : CompleteFor lib D) (hf : Wins A f)
    (hlist : ∀ x, ∃ i, f x = template (lib i) x) : Has D A := by
  apply (dec.em _).resolve_right
  intro hn
  let next := fun i p => unpack (Least.pick dec fun k => ImprovesOn D A f (lib i) p (unpack k))
  let p := Nat.rec (motive := fun _ => Prefix) (0,zeros) next
  have notYet (i : Nat) : ¬ Has D (localGame A f (p i)) := by
    induction i with
    | zero => rw [show p 0 = (0,zeros) from rfl,empty_local]; exact hn
    | succ i ih => exact (Least.spec dec (coded dec hc hf _ ih i)).1.2.1
  have step (i : Nat) : ImprovesOn D A f (lib i) (p i) (p (i+1)) :=
    (Least.spec dec (coded dec hc hf _ (notYet i) i)).1
  obtain ⟨x,hx⟩ := prefix_limit dec p (fun i => (step i).1)
  obtain ⟨i,hi⟩ := hlist x
  obtain ⟨j,hj,diff⟩ := (step i).2.2
  have e : Through (p (i+1)).2 x j := fun k hk => hx (i+1) k (Nat.lt_of_le_of_lt hk hj)
  exact diff (((hf.1 _ _ j e).trans (congrFun hi _)).trans
    (asRule_online (decode (lib i)) _ _ j e).symm)

noncomputable def select (dec : Tests) (C : Family) (pick : Family → Real) (A : Payoff) :=
  asStrategy (read dec (full dec C pick) A)

theorem select_spec (dec : Tests) (ad : AD) {C pick} (sel : Chooses C pick)
    (hf : Wins A f) (uses : ∀ x, ∃ v, C v ∧ f x = template v x)
    (p : Real) (hp : Follows 1 (select dec C pick A) p) : A (first p) (second p) := by
  obtain ⟨l,hl⟩ := listed ad sel
  obtain ⟨v,hv,_⟩ := uses zeros
  let lib := fun n => @ite Real (C (l n)) (dec _) (l n) v
  have all (i) : C (lib i) := by
    unfold lib
    split
    · assumption
    · exact hv
  have hlist (x) : ∃ i, f x = template (lib i) x := by
    obtain ⟨w,hw,e⟩ := uses x
    obtain ⟨i,rfl⟩ := hl _ hw
    exact ⟨i,by unfold lib; rwa [ite_eq_left hw]⟩
  obtain ⟨g,hg⟩ := recorded dec (complete dec C pick lib all) hf hlist
  have hd := sound dec _ _ sel
  unfold select at hp
  rw [read_eq dec hd hg] at hp
  have win := hd.valid _ _ hg
  rw [strategy_output win.1 hp]
  exact win.2 _

end ResponseGames.Template
