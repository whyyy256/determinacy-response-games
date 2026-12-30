import ResponseGames.Library
import ResponseGames.Loss

namespace ResponseGames.Dispatch

def asStrategy (f : Rule) : Strategy := fun n p => f (first p) (n/2)

theorem strategy_output {f : Rule} (hf : Online f) {p}
    (hp : Follows 1 (asStrategy f) p) : second p = f (first p) := by
  funext n
  unfold second
  rw [hp _ (by simp)]
  unfold asStrategy
  rw [half_odd]
  apply hf
  intro i l
  exact ite_eq_left (Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 l))

def asRule (t : Strategy) : Rule := fun x => second (contest true (encode t) x)

theorem asRule_spec (t : Strategy) (x : Real) :
    Follows 1 t (weave x (asRule t x)) := by
  let p := contest true (encode t) x
  have h : first p = x := contest_other true _ _
  have e : weave x (asRule t x) = p :=
    ext_play (by rw [first_weave,h]) (second_weave _ _)
  rw [e]
  exact contest_encoded true _ _

theorem asRule_online (t : Strategy) : Online (asRule t) := by
  intro x y n h
  have e : Through (first (weave x (asRule t x))) (first (weave y (asRule t y))) n :=
    by rwa [first_weave,first_weave]
  have a := causal_II (asRule_spec t x) (asRule_spec t y) e
  rwa [second_weave,second_weave] at a

/-- If for each I strategy a branch in A exists, AD yields an
online uniformization of A. No simultaneous choice of branches. -/
theorem online_of_meets (ad : AD) {A : Payoff}
    (h : ∀ s, ∃ p, Follows 0 s p ∧ A (first p) (second p)) : ∃ f, Wins A f := by
  rcases ad (fun p => ¬ A (first p) (second p)) with ⟨s,hs⟩|⟨t,ht⟩
  · obtain ⟨p,hp,ha⟩ := h s
    exact (hs p hp ha).elim
  · refine ⟨asRule t,asRule_online t,fun x => ?_⟩
    have e := (em_of_ad ad _).resolve_right (ht _ (asRule_spec t x))
    change A (first (weave x _)) (second (weave x _)) at e
    rwa [first_weave,second_weave] at e

def InList (lib : Nat → Real) (y : Real) : Prop := ∃ i, y = lib i

theorem selected (dec : Tests) (lib : Nat → Real) :
    ∃ F : Payoff → Strategy, ∀ A, Listed lib A → ∀ p, Follows 1 (F A) p →
      A (first p) (second p) := by
  obtain ⟨F,hF⟩ := uniform_listed dec lib
  refine ⟨fun A => asStrategy (F A),fun A h p hp => ?_⟩
  have hw := hF _ h
  rw [strategy_output hw.1 hp]
  exact hw.2 _

/-- A function represented by a total single-valued real graph can
be evaluated digit by digit, using only least-number search. -/
noncomputable def graphRead {I : Type} (dec : Tests) (g : I → Real → Prop)
    (i : I) : Real := fun n => Least.pick dec (fun k => ∃ y, g i y ∧ y n = k)

theorem graphRead_mem {I : Type} (dec : Tests) {g : I → Real → Prop}
    (hf : Functional g) (i : I) : g i (graphRead dec g i) := by
  obtain ⟨y,hy⟩ := hf.1 i
  have e : graphRead dec g i = y := by
    funext n
    obtain ⟨z,hz,h⟩ := (Least.spec dec (P := fun k => ∃ v, g i v ∧ v n = k)
      ⟨_,y,hy,rfl⟩).1
    have eq := hf.2 i _ _ hz hy
    subst z
    exact h.symm
  rwa [e]

end ResponseGames.Dispatch
