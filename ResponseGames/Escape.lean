import ResponseGames.Tower
import ResponseGames.Fusion

namespace ResponseGames

/-- Any real-valued operation on countable sets belongs to its argument
somewhere. The tower proof does not require an ordinal library. -/
theorem no_escape (ad : AD) (pick : Family → Real) :
    ∃ A, Small A ∧ A (pick A) := by
  open Tower in
  let F : Rel Real Unit → Rel Real Unit := fun a x _ =>
    a x () ∨ (Small (fun y => a y ()) ∧ x = pick (fun y => a y ()))
  have inc : ∀ a, Tower.Sub a (F a) := fun _ _ _ h => .inl h
  let A := fun x => ∃ a, Tower.Stage F a ∧ a x ()
  let L := fun y x => ∀ a, Tower.Stage F a → a x () → a y ()
  have total : ∀ x y, A x → A y → L x y ∨ L y x := by
    intro x y _ _
    rcases em_of_ad ad (∃ a, Tower.Stage F a ∧ a y () ∧ ¬ a x ()) with ⟨a,ha,hy,hx⟩|hn
    · right
      intro b hb h
      rcases Tower.stages_chain F (em_of_ad ad) inc a b ha hb with l|r
      · exact l _ _ hy
      · exact (hx (r _ _ h)).elim
    · exact .inl (fun a ha hy => (em_of_ad ad _).resolve_right (fun e => hn ⟨a,ha,hy,e⟩))
  have lower (x) (hx : A x) : Small (fun y => A y ∧ L y x) := by
    obtain ⟨a,ha,hx⟩ := hx
    induction ha with
    | @step a ha ih =>
      rcases (show F a x () from hx) with h|⟨small,_⟩
      · exact ih h
      · obtain ⟨f,hf⟩ := small
        refine ⟨fun n => match n with | 0 => pick (fun y => a y ()) | n+1 => f n,?_⟩
        intro y hy
        rcases hy.2 _ (Tower.Stage.step ha) hx with h|⟨_,h⟩
        · obtain ⟨n,hn⟩ := hf _ h
          exact ⟨n+1,hn⟩
        · exact ⟨0,h.symm⟩
    | limit U _ ih =>
      obtain ⟨b,hb,h⟩ := hx
      exact ih b hb h
  have small := small_lower_sections ad A L total lower
  have top : Tower.Stage F (Tower.join (Tower.Stage F)) := .limit _ (fun _ h => h)
  exact ⟨A,small,_,.step top,.inr ⟨small,rfl⟩⟩

end ResponseGames
