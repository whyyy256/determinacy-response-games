import Std

/-! Unbounded search on natural numbers. Type-valued excluded middle
makes the tests decidable, with no choice operation on arbitrary types. -/
namespace ResponseGames

abbrev Tests := ∀ P : Prop, Decidable P

theorem Tests.em (dec : Tests) (p : Prop) : p ∨ ¬p := @Decidable.em p (dec p)

namespace Least

def later (P : Nat → Prop) (m n : Nat) := m = n+1 ∧ ¬ P n

theorem terminates {P : Nat → Prop} (h : ∃ k, P k) : Acc (later P) 0 := by
  obtain ⟨k,hk⟩ := h
  have step (l : Nat) : ∀ n, n + l = k → Acc (later P) n := by
    induction l with
    | zero =>
      intro n he
      have e : n = k := he
      subst n
      exact Acc.intro _ fun _ a => (a.2 hk).elim
    | succ l ih =>
      intro n he
      refine Acc.intro _ ?_
      rintro _ ⟨rfl,_⟩
      exact ih _ (by rw [Nat.succ_add]; exact he)
  exact step k 0 (Nat.zero_add _)

def Minimal (P : Nat → Prop) (n i : Nat) :=
  n ≤ i ∧ P i ∧ ∀ j, n ≤ j → P j → i ≤ j

noncomputable def search (dec : Tests) (P : Nat → Prop) (n : Nat) (h : Acc (later P) n) :
    {i // Minimal P n i} :=
  Acc.rec (motive := fun m _ => {i // Minimal P m i})
    (fun m _ ih => @dite _ (P m) (dec _) (fun hm =>
      ⟨m,Nat.le_refl _,hm,fun _ hle _ => hle⟩) (fun hn =>
      let r := ih (m+1) ⟨rfl,hn⟩
      ⟨r.val, Nat.le_of_succ_le r.property.1,r.property.2.1,
       fun j hle hj => r.property.2.2 j
         (Nat.lt_of_le_of_ne hle (fun e => hn (e.symm ▸ hj))) hj⟩)) h

noncomputable def pick (dec : Tests) (P : Nat → Prop) : Nat :=
  @dite _ (∃ i, P i) (dec _) (fun h => (search dec P 0 (terminates h)).val) (fun _ => 0)

theorem spec (dec : Tests) {P : Nat → Prop} (h : ∃ i, P i) :
    P (pick dec P) ∧ ∀ j, P j → pick dec P ≤ j := by
  unfold pick
  rw [dite_eq_left h]
  have hp := (search dec P 0 (terminates h)).property
  exact ⟨hp.2.1,fun j => hp.2.2 j (Nat.zero_le _)⟩

end Least
end ResponseGames
