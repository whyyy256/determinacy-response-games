import ResponseGames.Play

/-!
A direct choice-free strategy-stealing proof. Interpret a move m as a
block of length m+1. Merging two consecutive blocks changes the parity
of the numbering of all subsequent endpoints.
-/
namespace ResponseGames

abbrev Family := Real → Prop
def InhabitedSet (S : Family) : Prop := ∃ w, S w

/-- Graphs, rather than a metatheoretic operation extracting data from ∃. -/
structure Picks (C : Family → Real → Prop) : Prop where
  total : ∀ S, InhabitedSet S → ∃ w, C S w
  mem : ∀ S w, C S w → S w
  unique : ∀ S u v, C S u → C S v → u = v

def ChoiceR : Prop := ∃ C, Picks C

def endpoint (p : Real) : Nat → Nat
  | 0 => 0
  | n+1 => endpoint p n + p n + 1

theorem endpoint_inj (p : Real) {i j : Nat} (h : endpoint p i = endpoint p j) :
    i = j := by
  have lt : ∀ m n, m < n → endpoint p m < endpoint p n := by
    intro m n
    induction n with
    | zero => exact fun h => (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      intro hmn
      rw [endpoint]
      by_cases e : m = n
      · subst m; exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
      · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (ih
          (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hmn) e))) (Nat.le_add_right _ _))
  exact Nat.le_antisymm
    (Nat.le_of_not_lt fun e => (Nat.ne_of_lt (lt _ _ e)) h.symm)
    (Nat.le_of_not_lt fun e => (Nat.ne_of_lt (lt _ _ e)) h)

def merge (j : Nat) (p : Real) : Real := fun n =>
  if n < j then p n else if n = j then p n + p (n+1) + 1 else p (n+1)

theorem merge_end (j : Nat) (p : Real) (n : Nat) (h : j < n) :
    endpoint (merge j p) n = endpoint p (n+1) := by
  have pre : ∀ i, i ≤ j → endpoint (merge j p) i = endpoint p i := by
    intro i
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      simp only [endpoint, ih (Nat.le_of_lt hi), merge, ite_eq_left (show i < j from hi)]
  induction n with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    by_cases e : n = j
    · subst n
      rw [endpoint, pre j (Nat.le_refl _), endpoint, endpoint]
      simp [merge]
      simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    · have hj := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) (Ne.symm e)
      rw [endpoint, ih hj]
      change _ = endpoint p (n+1) + p (n+1) + 1
      simp [merge, Nat.lt_asymm hj, e]

def MatchAt (p r : Real) (a b : Nat) : Prop :=
  ∀ n, endpoint p (a+n) = endpoint r (b+n)

def orbit (p : Real) : Family := fun r => ∃ a b, MatchAt p r a b

theorem orbit_mem (p : Real) : orbit p p := ⟨0,0,fun _ => rfl⟩

private theorem pad (j a n : Nat) : j < a+(j+1+n) :=
  Nat.lt_of_lt_of_le (Nat.lt_add_right n (Nat.lt_succ_self _)) (Nat.le_add_left _ _)

theorem merge_orbit (p : Real) (j : Nat) : orbit (merge j p) = orbit p := by
  funext r
  apply propext
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨a+j+1+1,b+j+1,fun n => ?_⟩
    have e := h (j+1+n)
    rw [merge_end j p _ (pad j a n)] at e
    rw [show a+j+1+1+n = a+(j+1+n)+1 by simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm], show b+j+1+n = b+(j+1+n) by simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]]
    exact e
  · rintro ⟨a,b,h⟩
    refine ⟨a+j+1,b+j+1+1,fun n => ?_⟩
    rw [merge_end j p _ (Nat.lt_add_right n (Nat.lt_succ_of_le (Nat.le_add_left j a)))]
    have e := h (j+1+1+n)
    rw [show a+j+1+n+1 = a+(j+1+1+n) by simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm], show b+j+1+1+n = b+(j+1+1+n) by simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]]
    exact e

theorem merge_parity {p r : Real} {j a b c d : Nat}
    (h : MatchAt p r a b) (g : MatchAt (merge j p) r c d) :
    a % 2 = b % 2 ↔ ¬ c % 2 = d % 2 := by
  have e := h (c+j+2)
  have f := g (a+j+1)
  rw [merge_end j p _ (Nat.lt_add_left c (Nat.lt_succ_of_le (Nat.le_add_left j a))),
      show c+(a+j+1)+1 = a+(c+j+2) by change _ = a+(c+j+(1+1)); simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]] at f
  have eq := congrArg (fun t => t%2) (endpoint_inj r (e.symm.trans f))
  change (b+(c+j+2))%2 = (d+(a+j+1))%2 at eq
  rw [show b+(c+j+2) = ((b+c)+2)+j by simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm],
      show d+(a+j+1) = ((d+a)+1)+j by simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]] at eq
  simp only [Nat.add_mod _ j 2, Nat.add_mod (b+c) 2 2, Nat.add_mod (d+a) 1 2,
    Nat.add_mod b c 2, Nat.add_mod d a 2] at eq
  rcases Nat.mod_two_eq_zero_or_one a with ha|ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb|hb <;>
    rcases Nat.mod_two_eq_zero_or_one c with hc|hc <;>
    rcases Nat.mod_two_eq_zero_or_one d with hd|hd <;>
    rcases Nat.mod_two_eq_zero_or_one j with hj|hj <;>
    simp [ha,hb,hc,hd,hj] at eq ⊢

/-- Two plays of the same strategy. For I merge blocks 1 and 2,
for II merge blocks 0 and 1 (zero-based indexing). -/
theorem twin (k : Nat) (hk : k ≤ 1) (s : Strategy) :
    ∃ p, Follows k s p ∧ Follows k s (merge (1-k) p) := by
  let j := 1-k
  let u : Strategy := fun n x =>
    if n%2 = k then s n x else s (n-1) (cut (merge j x) (n-1))
  let p := run u
  have hp : Follows k s p := by
    intro n hn
    exact (run_spec u n).trans (ite_eq_left hn)
  refine ⟨p,hp,?_⟩
  intro n hn
  change merge j p n = s n (cut (merge j p) n)
  by_cases h : n < j
  · have ez := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le h (Nat.sub_le 1 k))
    have e : cut (merge j p) n = cut p n := by funext; simp [cut, ez]
    rw [e, ← hp n hn]
    simp [merge,h]
  · have hj : n ≠ j := by
      intro e
      subst n
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with he|he <;>
        unfold j at hn <;> rw [he] at hn <;> exact absurd hn (by decide)
    have eq : cut (merge j (cut p (n+1))) n = cut (merge j p) n := by
      funext m
      by_cases hm : m < n
      · simp [cut, merge, hm, Nat.lt_succ_of_lt hm]
      · simp [cut, hm]
    have e : p (n+1) = s n (cut (merge j (cut p (n+1))) n) := by
      have he := run_spec u (n+1)
      change p (n+1) = u (n+1) (cut p (n+1)) at he
      have ne : (n+1)%2 ≠ k := by
        rw [Nat.add_mod, hn]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with h'|h' <;> simp [h']
      simpa [u, ne] using he
    rw [eq] at e
    simpa [merge, h, hj] using e

def colour (C : Family → Real → Prop) (p : Real) : Prop :=
  ∃ r a b, C (orbit p) r ∧ MatchAt p r a b ∧ a%2 = b%2

theorem colour_flip {C} (hc : Picks C) (p : Real) (j : Nat) :
    colour C (merge j p) ↔ ¬ colour C p := by
  unfold colour
  rw [merge_orbit]
  constructor
  · rintro ⟨r,c,d,cr,g,cd⟩ ⟨t,a,b,ct,h,ab⟩
    have e := hc.unique _ _ _ cr ct
    subst t
    exact (merge_parity h g).mp ab cd
  · intro hn
    obtain ⟨r,cr⟩ := hc.total (orbit p) ⟨p,orbit_mem p⟩
    have mem := hc.mem _ _ cr
    have mem' : orbit (merge j p) r := by rwa [merge_orbit]
    obtain ⟨a,b,h⟩ := mem
    obtain ⟨c,d,g⟩ := mem'
    refine ⟨r,c,d,cr,g,?_⟩
    by_cases cd : c%2 = d%2
    · exact cd
    · exact (hn ⟨r,a,b,cr,h,(merge_parity h g).mpr cd⟩).elim

theorem ad_no_choice (ad : AD) : ¬ ChoiceR := by
  rintro ⟨C,hc⟩
  rcases ad (colour C) with ⟨s,h⟩ | ⟨t,h⟩
  · obtain ⟨p,hp,hq⟩ := twin 0 (by decide) s
    exact (colour_flip hc p _).mp (h _ hq) (h _ hp)
  · obtain ⟨p,hp,hq⟩ := twin 1 (by decide) t
    exact h _ hq ((colour_flip hc p _).mpr (h _ hp))

end ResponseGames
