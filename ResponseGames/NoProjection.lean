import ResponseGames.Cone
import ResponseGames.Recursion

namespace ResponseGames.Tree

/-- The well-founded game has a side with a uniform family on a cone. -/
theorem guided_side (D : Degrees) (em : ∀ P : Prop, P ∨ ¬P)
    (T : Tree) (cmp : D.Compare) (g : Guide) (hg : T.valid D g) :
    ∃ (a : Bool) (f : Real → Policy) (v : Real),
      (∀ d e, D.Same d e → f d = f e) ∧
      ∀ d, D.le v d → T.forces (!a) (f d) (D.Test a d) := by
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

theorem tree_side (D : Degrees) (em : ∀ P : Prop, P ∨ ¬P) (u : UniformReal)
    (T : Tree) :
    ∃ (a : Bool) (f : Real → Policy) (v : Real),
      (∀ d e, D.Same d e → f d = f e) ∧
      ∀ d, D.le v d → T.forces (!a) (f d) (D.Test a d) := by
  obtain ⟨g,hg⟩ := guide_exists D em u T
  obtain ⟨cmp⟩ := D.compare_exists em u
  exact guided_side D em T cmp g hg

def degrees := Term.model Term.jump Term.diagonal

theorem conflict (ad : AD) (T : Tree) (proj : T.ProjectsBoth) (a : Bool)
    (f : Real → Policy) (v : Real) (hs : ∀ d e, degrees.Same d e → f d = f e)
    (h : ∀ d, degrees.le v d → T.forces (!a) (f d) (degrees.Test a d)) :
    False := by
  obtain ⟨φ,hφ⟩ := proj
  have hi : Term.Invariant (fun d => φ a (f d)) :=
    fun d e l r => congrArg (φ a) (hs d e ⟨l,r⟩)
  obtain ⟨d,p,hd,hp,low,high⟩ := Term.counterplay ad a _ hi v
  exact (hφ a (f d) _ (h d hd) p hp).elim (fun hl => hl low) (fun hh => hh high)

/-- No well-founded full real-move game with natural-game outcomes
admits simultaneous projections under AD plus real uniformization. -/
theorem no_projection (ad : AD) (u : UniformReal) (T : Tree) : ¬ T.ProjectsBoth := by
  intro proj
  obtain ⟨a,f,v,hs,h⟩ := tree_side degrees (em_of_ad ad) u T
  exact conflict ad T proj a f v hs h

end ResponseGames.Tree
