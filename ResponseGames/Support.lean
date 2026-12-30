import ResponseGames.Size

namespace ResponseGames.Tickets

variable {E : Type} (π : E → Real)

/-- Every node on a branch obtained from a real-indexed family is
supported by one of finitely many branches for that family. -/
def Supported :=
  ∀ g : Real → E → Prop, Functional g → ∃ l : List Real,
    ∀ y, image π g y → ∀ n, ∃ w, w ∈ l ∧ Through y w n

theorem exclude (em : ∀ P : Prop, P ∨ ¬P) (l : List Real) (v : Real) (h : v ∉ l) :
    ∃ n, ∀ w, w ∈ l → ¬ Through v w n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    have ne : v ≠ x := fun e => h (by rw [e]; exact .head _)
    have ex : ∃ i, v i ≠ x i := (em _).resolve_right (fun hn =>
      ne (funext fun i => (em _).resolve_right (fun e => hn ⟨i,e⟩)))
    obtain ⟨i,hi⟩ := ex
    obtain ⟨n,hn⟩ := ih (fun e => h (.tail _ e))
    refine ⟨i+n,?_⟩
    intro w hw ht
    cases hw with
    | head => exact hi (ht _ (Nat.le_add_right _ _))
    | tail _ hw => exact hn _ hw (fun j l => ht _ (Nat.le_trans l (Nat.le_add_left _ _)))

theorem supported_choice (dec : Tests) (support : Supported π)
    (onto : ∀ y, ∃ e, π e = y) : LocalChoice π := by
  obtain ⟨choose,hc⟩ := Neighborhood.cylinder_loeb dec
  refine ⟨onto,fun g S => choose (fun y => image π g y ∧ S y),?_⟩
  intro g hg S h
  obtain ⟨l,hl⟩ := support g hg
  have sub (y) (hy : image π g y) : y ∈ l := by
    apply (dec.em _).resolve_right
    intro hn
    obtain ⟨n,e⟩ := exclude dec.em l y hn
    obtain ⟨w,hw,he⟩ := hl y hy n
    exact e _ hw he
  let C := fun y => image π g y ∧ S y
  apply hc C _ h
  intro v hv
  obtain ⟨n,hn⟩ := exclude dec.em (l.filter (fun x => @decide (C x) (dec _))) v
    (fun e => hv ((@decide_eq_true_iff _ (dec _)).mp (List.mem_filter.mp e).2))
  refine ⟨n,?_⟩
  intro x hx he
  have mem : x ∈ l.filter (fun y => @decide (C y) (dec _)) := List.mem_filter.mpr
    ⟨sub x he.1,(@decide_eq_true_iff _ (dec _)).mpr he⟩
  exact hn x mem (fun i hi => (hx.2 i hi).symm)

theorem supported_protocol (dec : Tests) (ad : AD) (support : Supported π)
    (onto : ∀ y, ∃ e, π e = y) :
    ∃ P : Protocol Real E, P.HasProjection ∧ ∀ A, P.Determines A :=
  realize π dec ad (supported_choice π dec support onto)

end ResponseGames.Tickets
