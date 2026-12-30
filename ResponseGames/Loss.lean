import ResponseGames.Spectrum

namespace ResponseGames

/-- Player II is asked to follow t. -/
def deviate (t : Strategy) (p : Real) : Prop := ¬ Follows 1 t p

theorem ordinary_follow (t : Strategy) : Determined (deviate t) :=
  .inr ⟨t,fun _ hp hn => hn hp⟩

def avoidScript (y : Real) (p : Real) : Prop := second p ≠ y

theorem script_eq {y p : Real} (h : Follows 1 (script y) p) : second p = y := by
  funext n
  unfold second
  rw [h _ (by simp)]
  exact congrArg y (half_odd n)

theorem ordinary_script (y : Real) : Determined (avoidScript y) :=
  .inr ⟨script y,fun _ hp hn => hn (script_eq hp)⟩

namespace Protocol
variable {I B : Type} (P : Protocol I B)

theorem forces_script (ad : AD) (y : Real) :
    P.Determines (avoidScript y) ↔
      ∃ g, P.LegalReply g ∧ ∀ i b, g i b → second (P.out i b) = y := by
  constructor
  · rintro (⟨i,h⟩|⟨g,hg,h⟩)
    · obtain ⟨b,hb,e⟩ := P.liftPlay i y
      exact (h b hb (by rw [e,against_II])).elim
    · exact ⟨g,hg,fun i b hb => (em_of_ad ad _).resolve_right (h i b hb)⟩
  · rintro ⟨g,hg,h⟩
    exact .inr ⟨g,hg,fun i b hb hn => hn (h i b hb)⟩

theorem script_in_spectrum (ad : AD) (x : Real) {y} (h : P.Determines (avoidScript y)) :
    P.Spectrum x y := by
  obtain ⟨g,hg,he⟩ := (P.forces_script ad y).mp h
  exact ⟨g,hg,fun i b hb n _ => congrFun (he _ _ hb) n⟩

/-- Every ordinary script is winning for its test. Only countably
many of these tests can be determined after pullback. -/
theorem countably_many_scripts (ad : AD) (proj : P.HasProjection) (code : I → B → Real)
    (inj : ∀ i b i' b', code i b = code i' b' → i = i' ∧ b = b') :
    Small (fun y => P.Determines (avoidScript y)) :=
  (P.spectrum_small ad proj code inj zeros).sub (fun _ h => P.script_in_spectrum ad _ h)

/-- A perfect family of failed pullbacks in the concrete full real case,
with all the original games determined. -/
theorem many_failures (P : Protocol Real Real) (ad : AD) (proj : P.HasProjection) :
    ∃ f : Real → Real, (∀ x y, f x = f y → x = y) ∧
      (∀ x, Determined (avoidScript (f x)) ∧ ¬ P.Determines (avoidScript (f x))) ∧
      (∀ x n, f x (2*n+1) = x n) := by
  have inj (i b j c : Real) (h : weave i b = weave j c) : i = j ∧ b = c :=
    ⟨by simpa only [first_weave] using congrArg first h,
     by simpa only [second_weave] using congrArg second h⟩
  obtain ⟨g,hg⟩ := P.countably_many_scripts ad proj weave inj
  let z := fun i => g i (2*i) + 1
  refine ⟨weave z,fun x y e => ?_,fun x => ⟨ordinary_script _,?_⟩,
    fun x n => congrFun (second_weave z x) n⟩
  · simpa only [second_weave] using congrArg second e
  · intro h
    obtain ⟨i,he⟩ := hg _ h
    have eq : g i (2*i) = z i := (congrFun he _).trans (congrFun (first_weave z x) i)
    exact Nat.ne_of_lt (Nat.lt_succ_self _) eq

/-- The I-projection prevents any I move from refuting a strategy-following
test, by playing the two ordinary strategies against each other. -/
theorem play_both (s t : Strategy) : ∃ p, Follows 0 s p ∧ Follows 1 t p := by
  let r := fun n p => if n%2 = 0 then s n p else t n p
  refine ⟨run r,fun n hn => (run_spec r n).trans (ite_eq_left hn),
    fun n hn => (run_spec r n).trans (ite_eq_right ?_)⟩
  exact fun h => Nat.zero_ne_one (h.symm.trans hn)

theorem strategy_in_spectrum (ad : AD) {t} (h : P.Determines (deviate t))
    {x p} (hp : Follows 1 t p) (he : first p = x) : P.Spectrum x (second p) := by
  rcases h with ⟨i,hi⟩|⟨g,hg,h⟩
  · obtain ⟨q,hq,hq'⟩ := play_both (P.row i) t
    obtain ⟨b,hb,e⟩ := P.liftPlay i (second q)
    rw [against_eq hq] at e
    exact (hi b hb (by rwa [e])).elim
  · refine ⟨g,hg,fun i b hb n hs => ?_⟩
    have hf : Follows 1 t (P.out i b) := (em_of_ad ad _).resolve_right (h i b hb)
    exact causal_II hf hp (by rwa [he])

end Protocol
end ResponseGames
