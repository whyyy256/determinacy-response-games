import ResponseGames.Cone
import ResponseGames.Recursion

namespace ResponseGames.Tree

/-- The well-founded game has a side with a uniform family on a cone. -/
theorem tree_side (D : Degrees) (em : ∀ P : Prop, P ∨ ¬P) (u : UniformReal)
    (T : Tree) :
    ∃ (a : Bool) (f : Real → Policy) (v : Real),
      (∀ d e, D.Same d e → f d = f e) ∧
      ∀ d, D.le v d → T.forces (!a) (f d) (D.Test a d) := by
  obtain ⟨g,hg⟩ := guide_exists D em u T
  obtain ⟨cmp⟩ := D.compare_exists em u
  have h := plan_spec D cmp em T g hg false []
  have hs := @plan_same D cmp T g false []
  rcases em (T.positive D false []) with hp|hn
  · refine ⟨false,T.plan D cmp g false [],T.bound D g false [],
      fun _ _ he => hs he,fun d hd => ?_⟩
    apply mono ((h d).1 hp)
    rintro p (ht|⟨_,hb⟩)
    · exact ht
    · exact .inr (fun e => hb (D.trans hd e))
  · refine ⟨true,T.plan D cmp g false [],zeros,
      fun _ _ he => hs he,fun d _ => ?_⟩
    apply mono ((h d).2 hn)
    exact fun _ hbad => hbad.resolve_right (fun hn' => hn' trivial)

/-- No well-founded full real-move game with natural-game outcomes
admits simultaneous, payoff-independent projections for both sides. -/
theorem no_projection (ad : AD) (u : UniformReal) (T : Tree) : ¬ T.ProjectsBoth := by
  rintro ⟨φ,hφ⟩
  obtain ⟨jump,hj⟩ := Term.diagonal u
  let D := Term.model jump hj
  obtain ⟨a,f,v,hs,h⟩ := tree_side D (em_of_ad ad) u T
  have hi : Term.Invariant (fun d => φ a (f d)) :=
    fun d e l r => congrArg (φ a) (hs d e ⟨l,r⟩)
  obtain ⟨d,p,hd,hp,low,high⟩ := Term.counterplay ad u a _ hi v
  exact (hφ a (f d) _ (h d hd) p hp).elim (fun hl => hl low) (fun hh => hh high)

end ResponseGames.Tree
