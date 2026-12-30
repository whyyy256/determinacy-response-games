import ResponseGames.Countable
import ResponseGames.Expressions

/-!
Martin's cone argument for the finite-expression preorder. It suffices
that playing a coded strategy against a stream above its code stays
in the degree of the stream.
-/
namespace ResponseGames.Term

def Cone (P : Real → Prop) := ∃ b, ∀ d, Red b d → P d
def Invariant {X : Type} (F : Real → X) := ∀ d e, Red d e → Red e d → F d = F e

theorem contest_spec (s : Strategy) (a : Bool) :
    ∃ r, ∀ d, Follows a.toNat s (contest a r d) ∧ moves (!a) (contest a r d) = d := by
  let r := encode s
  have hr : ∀ n p, decode r n (cut p n) = s n (cut p n) := encode_spec s
  refine ⟨r,fun d => ⟨?_,contest_other a r d⟩⟩
  intro n hn
  exact (contest_follows a r d n hn).trans (hr _ _)

theorem cone_law (ad : AD) (P : Real → Prop) (h : Invariant P) :
    Cone P ∨ Cone (fun d => ¬ P d) := by
  have win (a : Bool) (s : Strategy) (Q : Real → Prop)
      (hs : ∀ p, Follows a.toNat s p → Q p) (hq : Invariant Q) : Cone Q := by
    obtain ⟨r,hr⟩ := contest_spec s a
    refine ⟨r,fun d hd => ?_⟩
    obtain ⟨hf,hm⟩ := hr d
    have rev : Red d (contest a r d) := by
      have hv := moves_red (!a) (contest a r d)
      rwa [hm] at hv
    rw [← hq _ _ (contest_red hd a) rev]
    exact hs _ hf
  rcases ad P with ⟨s,hs⟩|⟨s,hs⟩
  · exact .inl (win false s P hs h)
  · exact .inr (win true s _ hs (fun d e l r => congrArg Not (h d e l r)))

theorem cones (ad : AD) (P : Nat → Real → Prop) (h : ∀ i, Cone (P i)) :
    Cone (fun d => ∀ i, P i d) := by
  obtain ⟨g,hg⟩ := countable_choice ad (fun i b => ∀ d, Red b d → P i d)
  obtain ⟨b,hb⟩ := upper g
  exact ⟨b,fun d hd i => hg i (h i) d (trans (hb i) hd)⟩

theorem constant_digit (ad : AD) (F : Real → Nat) (hf : Invariant F) :
    ∃ n, Cone (fun d => F d = n) := by
  apply (em_of_ad ad _).resolve_right
  intro hn
  have h : ∀ i, Cone (fun d => ¬ F d = i) := by
    intro i
    have hi : Invariant (fun d => F d = i) := by
      intro d e l r
      simp only [hf d e l r]
    exact (cone_law ad _ hi).resolve_left (fun h => hn ⟨i,h⟩)
  obtain ⟨b,hb⟩ := cones ad _ h
  exact hb b (refl b) (F b) rfl

/-- Constancy is required only on actual finite histories. -/
theorem constant_policy (ad : AD) (F : Real → Strategy)
    (hf : Invariant F) :
    ∃ b, ∀ d, Red b d → ∀ n p, F d n (cut p n) = F b n (cut p n) := by
  let P := fun i d => ∀ n p, hist n p = i →
    ∀ e, Red d e → F e n (cut p n) = F d n (cut p n)
  have h : ∀ i, Cone (P i) := by
    intro i
    rcases em_of_ad ad (∃ n p, hist n p = i) with ⟨n,p,rfl⟩|hn
    · have hg : Invariant (fun d => F d n (cut p n)) := by
        intro d e l r
        simp only [hf d e l r]
      obtain ⟨k,b,hb⟩ := constant_digit ad _ hg
      refine ⟨b,?_⟩
      intro d hd m q eq e he
      obtain ⟨rfl,ee⟩ := hist_inj eq
      rw [ee]
      exact (hb e (trans hd he)).trans (hb d hd).symm
    · exact ⟨zeros,fun _ _ n p e => (hn ⟨n,p,e⟩).elim⟩
  obtain ⟨b,hb⟩ := cones ad P h
  exact ⟨b,fun d hd n p => hb b (refl b) _ n p rfl d hd⟩

/-- Diagonalize a degree-invariant family of ordinary strategies
above an arbitrary given bound. -/
theorem counterplay (ad : AD) (a : Bool) (F : Real → Strategy)
    (hf : Invariant F) (v : Real) :
    ∃ d p, Red v d ∧ Follows a.toNat (F d) p ∧ Red (moves a p) d ∧
      Red d (moves (!a) p) := by
  obtain ⟨b,hb⟩ := constant_policy ad F hf
  obtain ⟨r,hr⟩ := contest_spec (F b) a
  obtain ⟨z,hz,hv⟩ := upper_pair b v
  obtain ⟨d,hd,hrr⟩ := upper_pair z r
  obtain ⟨h,hm⟩ := hr d
  refine ⟨d,contest a r d,trans hv hd,?_,trans (moves_red _ _) (contest_red hrr a),?_⟩
  · intro n hn
    exact (h n hn).trans (hb d (trans hz hd) n _).symm
  · rw [hm]
    exact refl d

end ResponseGames.Term
