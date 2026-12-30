import ResponseGames.Scripts

/-!
Countable choices used below are consequences of AD. All function
values at histories outside a relation's domain may be arbitrary.
-/
namespace ResponseGames

def Small (A : Family) : Prop := ∃ f : Nat → Real, ∀ x, A x → ∃ n, f n = x

theorem Small.sub {A B : Family} (h : Small A) (e : ∀ x, B x → A x) : Small B := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun x hx => hf x (e x hx)⟩

theorem small_false : ¬ Small (fun _ => True) := by
  rintro ⟨f,h⟩
  obtain ⟨i,e⟩ := h (fun i => f i i + 1) trivial
  exact Nat.ne_of_lt (Nat.lt_succ_self _) (congrFun e i)

/-- Have I choose an index, then ask II for a witness if possible. -/
theorem countable_choice (ad : AD) (R : Nat → Real → Prop) :
    ∃ f : Nat → Real, ∀ i, (∃ x, R i x) → R i (f i) := by
  let Q := fun p : Real => (∃ x, R (p 0) x) → R (p 0) (second p)
  rcases ad (fun p => ¬ Q p) with ⟨s,hs⟩|⟨t,ht⟩
  · have e (y : Real) : against s y 0 = s 0 zeros := by
      rw [against_I s y 0 rfl]
      have h : cut (against s y) 0 = zeros := by funext; simp [cut,zeros]
      rw [h]
    have h (y : Real) : ¬ ((∃ x, R (s 0 zeros) x) → R (s 0 zeros) y) := by
      have k := hs _ (against_I s y)
      change ¬ Q (against s y) at k
      unfold Q at k
      rwa [e,against_II] at k
    rcases em_of_ad ad (∃ x, R (s 0 zeros) x) with ⟨y,hy⟩|he
    · exact (h y (fun _ => hy)).elim
    · exact (h zeros (fun z => (he z).elim)).elim
  · let p := fun i : Nat => run (fun n x => if n%2=1 then t n x else i)
    refine ⟨fun i => second (p i),fun i => ?_⟩
    have hp : Follows 1 t (p i) := by
      intro n hn
      unfold p
      rw [run_spec,ite_eq_left hn]
    have e : p i 0 = i := by unfold p; rw [run_spec,ite_eq_right (by decide)]
    have z := (em_of_ad ad _).resolve_right (ht _ hp)
    unfold Q at z
    rwa [e] at z

theorem choose_numbers (ad : AD) (R : Nat → Nat → Prop) :
    ∃ f : Nat → Nat, ∀ i, (∃ n, R i n) → R i (f i) := by
  obtain ⟨g,hg⟩ := countable_choice ad (fun i x => R i (x 0))
  exact ⟨fun i => g i 0,fun i h => hg i (h.elim fun n hn => ⟨fun _ => n,hn⟩)⟩

theorem small_union (ad : AD) (A : Nat → Family) (h : ∀ i, Small (A i)) :
    Small (fun x => ∃ i, A i x) := by
  let R := fun i z => ∀ x, A i x → ∃ j, column j z = x
  obtain ⟨g,hg⟩ := countable_choice ad R
  have hall (i) : R i (g i) := by
    obtain ⟨f,hf⟩ := h i
    apply hg
    refine ⟨fun k => f (unpair k).1 (unpair k).2,?_⟩
    intro x hx
    obtain ⟨j,rfl⟩ := hf x hx
    exact ⟨j,by funext; simp [column]⟩
  refine ⟨fun k => column (unpair k).2 (g (unpair k).1),?_⟩
  rintro x ⟨i,hx⟩
  obtain ⟨j,hj⟩ := hall i x hx
  exact ⟨pair i j,by simpa only [unpair_pair] using hj⟩

theorem cut_congr {p q : Real} {n : Nat} (h : ∀ i, i < n → p i = q i) :
    cut p n = cut q n := by
  funext i
  unfold cut
  split
  · exact h i (by assumption)
  · rfl

/-- The n-th move of I only needs the first n replies of II. -/
theorem causal_I (s : Strategy) {y z : Real} {n : Nat} (h : ∀ i, i < n → y i = z i) :
    first (against s y) n = first (against s z) n := by
  have earlier : ∀ j, j ≤ 2*n → against s y j = against s z j := by
    apply byEarlier
    intro j ih hj
    rcases Nat.mod_two_eq_zero_or_one j with h0|h1
    · rw [against_I s y j h0,against_I s z j h0]
      rw [cut_congr (p := against s y) (q := against s z)
        (fun k hk => ih k hk (Nat.le_trans (Nat.le_of_lt hk) hj))]
    · have e := odd_index h1
      have lt : j/2 < n :=
        Nat.lt_of_not_ge fun ge => Nat.not_lt_of_ge (Nat.mul_le_mul_left 2 ge) (show 2*(j/2) < 2*n from
          Nat.lt_of_lt_of_le (show 2*(j/2) < j from Nat.le_of_eq e) hj)
      have l := congrFun (against_II s y) (j/2)
      have r := congrFun (against_II s z) (j/2)
      unfold second at l r
      rw [e] at l r
      exact l.trans ((h _ lt).trans r.symm)
  exact earlier _ (Nat.le_refl _)

end ResponseGames
