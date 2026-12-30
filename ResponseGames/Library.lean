import ResponseGames.Dispatch

namespace ResponseGames.Dispatch

/-- Positions ending just after an input digit, plus the empty prefix. -/
abbrev Prefix := Nat × Real

def Extends (p q : Prefix) := p.1 ≤ q.1 ∧ ∀ k, k < p.1 → p.2 k = q.2 k

def localGame (A : Payoff) (f : Rule) (p : Prefix) : Payoff := fun u v =>
  (∀ i, i < p.1 → u i = p.2 i) →
    A u v ∧ ∀ i, i+1 < p.1 → v i = f p.2 i

theorem empty_local (A : Payoff) (f : Rule) : localGame A f (0,zeros) = A := by
  funext u v
  apply propext
  exact ⟨fun h => (h (fun i hi => (Nat.not_lt_zero i hi).elim)).1,
    fun h _ => ⟨h,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩⟩

variable {D : Table} {A : Payoff} {f : Rule} {lib : Nat → Real}

theorem online_prefix (hf : Online f) {p q : Prefix} (e : Extends p q) {i} (l : i < p.1) :
    f p.2 i = f q.2 i := hf _ _ _ (fun j hj => e.2 j (Nat.lt_of_le_of_lt hj l))

theorem local_cut (A : Payoff) (hf : Online f) (p : Prefix) :
    localGame A f (p.1, cut p.2 p.1) = localGame A f p := by
  have ext : Extends p (p.1,cut p.2 p.1) :=
    ⟨Nat.le_refl _,fun _ h => (ite_eq_left h).symm⟩
  funext u v
  apply propext
  constructor
  · intro h he
    obtain ⟨a,b⟩ := h (fun i hi => (he i hi).trans (ext.2 i hi))
    exact ⟨a,fun i hi => (b i hi).trans
      (online_prefix hf ext (Nat.lt_of_succ_lt hi)).symm⟩
  · intro h he
    obtain ⟨a,b⟩ := h (fun i hi => (he i hi).trans (ext.2 i hi).symm)
    exact ⟨a,fun i hi => (b i hi).trans (online_prefix hf ext (Nat.lt_of_succ_lt hi))⟩

theorem resume_local {p : Prefix} {x c : Real} {m : Nat}
    (earlier : ∀ i, i < p.1 → x i = p.2 i) (old : ∀ i, i < p.1 → f p.2 i = c i)
    (l : p.1 ≤ m) (agree : ∀ i, i < m → f x i = c i) :
    resume (localGame A f p) x c m = localGame A f (m+1,x) := by
  funext u v
  apply propext
  constructor
  · intro h he
    have ht : Through u x m := fun _ hi => he _ (Nat.lt_succ_of_le hi)
    obtain ⟨h1,h2⟩ := h ht
    have h3 := h1 (fun i hi => (ht i (Nat.le_trans (Nat.le_of_lt hi) l)).trans (earlier i hi))
    refine ⟨h3.1,fun i hi => ?_⟩
    have li := Nat.lt_of_succ_lt_succ hi
    exact (h2 i li).trans (agree i li).symm
  · intro h ht
    obtain ⟨a,b⟩ := h (fun _ hi => ht _ (Nat.le_of_lt_succ hi))
    have hv (i) (hi : i < m) : v i = c i :=
      (b i (Nat.succ_lt_succ hi)).trans (agree i hi)
    refine ⟨fun _ => ⟨a,?_⟩,hv⟩
    intro i hi
    have il := Nat.lt_of_succ_lt hi
    exact (hv _ (Nat.lt_of_lt_of_le il l)).trans (old i il).symm

def Avoid (f : Rule) (c : Real) (p : Prefix) : Prop := ∃ j, j < p.1 ∧ f p.2 j ≠ c j

def Improves (D : Table) (A : Payoff) (f : Rule) (c : Real) (p q : Prefix) :=
  Extends p q ∧ ¬ Has D (localGame A f q) ∧ Avoid f c q

/-- At an unrecorded position, any one proposed library member can be
permanently ruled out while retaining an unrecorded position. -/
theorem escape (dec : Tests) (hc : Complete lib D) (hf : Wins A f)
    (p : Prefix) (hn : ¬ Has D (localGame A f p)) (i : Nat) :
    ∃ q, Improves D A f (lib i) p q := by
  let c := lib i
  rcases dec.em (Avoid f c p) with he|he
  · exact ⟨p,⟨Nat.le_refl _,fun _ _ => rfl⟩,hn,he⟩
  have old (k) (hk : k < p.1) : f p.2 k = c k :=
    (dec.em _).resolve_right (fun z => he ⟨k,hk,z⟩)
  have ex : ∃ x, ¬ (localGame A f p x c ∨ ∃ m, Has D (resume (localGame A f p) x c m)) := by
    apply (dec.em _).resolve_right
    intro h
    apply hn
    apply hc _ i
    exact fun x => (dec.em _).resolve_right (fun h' => h ⟨x,h'⟩)
  obtain ⟨x,hx⟩ := ex
  have pre : ∀ j, j < p.1 → x j = p.2 j :=
    (dec.em _).resolve_right (fun h => hx (.inl (fun h' => (h h').elim)))
  have diff : ∃ j, f x j ≠ c j := by
    apply (dec.em _).resolve_right
    intro h
    have eq : f x = c := funext fun j => (dec.em _).resolve_right (fun z => h ⟨j,z⟩)
    apply hx
    left
    exact fun _ => ⟨by rw [← eq]; exact hf.2 _,fun j hj => (old j (Nat.lt_of_succ_lt hj)).symm⟩
  let m := Least.pick dec (fun j => f x j ≠ c j)
  obtain ⟨hm,low⟩ := Least.spec dec diff
  have l : p.1 ≤ m := by
    apply Nat.le_of_not_lt
    intro lt
    have e := hf.1 x p.2 m (fun j hj => pre _ (Nat.lt_of_le_of_lt hj lt))
    exact hm (e.trans (old m lt))
  have eq (j) (hj : j < m) : f x j = c j :=
    (dec.em _).resolve_right (fun e => Nat.not_le_of_gt hj (low _ e))
  refine ⟨(m+1,x),⟨Nat.le_succ_of_le l,fun j hj => (pre j hj).symm⟩,?_,
    m,Nat.lt_succ_self _,hm⟩
  intro has
  exact hx (.inr ⟨m,by rw [resume_local pre old l eq]; exact has⟩)

def unpack (k : Nat) : Prefix := unhist k k

theorem coded_escape (dec : Tests) (hc : Complete lib D) (hf : Wins A f)
    (p : Prefix) (hn : ¬ Has D (localGame A f p)) (i : Nat) :
    ∃ k, Improves D A f (lib i) p (unpack k) := by
  obtain ⟨q,hq,nq,j,hj,e⟩ := escape dec hc hf p hn i
  refine ⟨hist q.1 q.2,?_⟩
  rw [unpack,unhist_hist _ _ _ (hist_bound _ _)]
  have ext : Extends q (q.1,cut q.2 q.1) :=
    ⟨Nat.le_refl _,fun _ h => (ite_eq_left h).symm⟩
  exact ⟨⟨hq.1,fun k h => (hq.2 k h).trans (ext.2 k (Nat.lt_of_lt_of_le h hq.1))⟩,
    by rwa [local_cut A hf.1 q],
    j,hj,fun he => e ((online_prefix hf.1 ext hj).trans he)⟩

end ResponseGames.Dispatch

namespace ResponseGames.Dispatch

theorem prefix_limit (dec : Tests) (p : Nat → Prefix) (h : ∀ i, Extends (p i) (p (i+1))) :
    ∃ x : Real, ∀ i j, j < (p i).1 → (p i).2 j = x j := by
  have trans {m n} (e : m ≤ n) : Extends (p m) (p n) := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le e
    clear e
    induction l with
    | zero => exact ⟨Nat.le_refl _,fun _ _ => rfl⟩
    | succ l ih =>
      have ht := h (m+l)
      exact ⟨Nat.le_trans ih.1 ht.1,fun j hj =>
        (ih.2 j hj).trans (ht.2 j (Nat.lt_of_lt_of_le hj ih.1))⟩
  let firstAt := fun j => Least.pick dec (fun i => j < (p i).1)
  refine ⟨fun j => (p (firstAt j)).2 j,fun i j hj => ?_⟩
  obtain ⟨h1,h2⟩ := Least.spec dec (P := fun m => j < (p m).1) ⟨i,hj⟩
  exact ((trans (h2 _ hj)).2 j h1).symm

def Listed (lib : Nat → Real) (A : Payoff) :=
  ∃ f, Wins A f ∧ ∀ x, ∃ i, f x = lib i

theorem recorded (dec : Tests) {lib : Nat → Real} {D : Table} (hc : Complete lib D)
    {A} (h : Listed lib A) : Has D A := by
  obtain ⟨f,hf,hlist⟩ := h
  apply (dec.em _).resolve_right
  intro hn
  let next := fun i p => unpack (Least.pick dec fun k => Improves D A f (lib i) p (unpack k))
  let p := Nat.rec (motive := fun _ => Prefix) (0,zeros) next
  have notYet (i : Nat) : ¬ Has D (localGame A f (p i)) := by
    induction i with
    | zero => rw [show p 0 = (0,zeros) from rfl,empty_local]; exact hn
    | succ i ih => exact (Least.spec dec (coded_escape dec hc hf _ ih i)).1.2.1
  have step (i : Nat) : Improves D A f (lib i) (p i) (p (i+1)) :=
    (Least.spec dec (coded_escape dec hc hf _ (notYet i) i)).1
  obtain ⟨x,hx⟩ := prefix_limit dec p (fun i => (step i).1)
  obtain ⟨i,hi⟩ := hlist x
  obtain ⟨j,hj,diff⟩ := (step i).2.2
  apply diff
  exact (hf.1 (p (i+1)).2 x j (fun k hk => hx (i+1) k (Nat.lt_of_le_of_lt hk hj))).trans (congrFun hi _)

/-- One operator covers every payoff having a winning online response
drawn from the *fixed* list. There is no determinacy assumption. -/
theorem uniform_listed (dec : Tests) (lib : Nat → Real) :
    ∃ F : Payoff → Rule, ∀ A, Listed lib A → Wins A (F A) := by
  obtain ⟨D,hd,hc⟩ := table_exists dec lib
  refine ⟨read dec D,fun A h => ?_⟩
  obtain ⟨f,hf⟩ := recorded dec hc h
  rw [read_eq dec hd hf]
  exact hd.valid _ _ hf

end ResponseGames.Dispatch
