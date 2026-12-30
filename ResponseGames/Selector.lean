import ResponseGames.Online

/-!
For a fixed set of permitted output streams, countability is the
exact boundary for uniform selection of online winning responses.
-/
namespace ResponseGames.Dispatch

def Admits (C : Family) (A : Payoff) :=
  ∃ f, Wins A f ∧ ∀ x, C (f x)

def Selectable (C : Family) :=
  ∃ F : Payoff → Rule, ∀ A, Admits C A → AdmitsVia C A (F A)
where
  AdmitsVia (C : Family) (A : Payoff) (f : Rule) := Wins A f ∧ ∀ x, C (f x)

def WeakSelector (C : Family) :=
  ∃ F : Payoff → Rule, ∀ A, Admits C A → Wins A (F A)

theorem small_selectable (dec : Tests) {C : Family} (hc : Small C) : Selectable C := by
  obtain ⟨lib,hlib⟩ := hc
  obtain ⟨F,hF⟩ := uniform_listed dec lib
  let limit := fun A : Payoff => fun x y => A x y ∧ C y
  refine ⟨fun A => F (limit A),?_⟩
  rintro A ⟨f,hf,h⟩
  have listed : Listed lib (limit A) := by
    refine ⟨f,⟨hf.1,fun x => ⟨hf.2 x,h x⟩⟩,fun x => ?_⟩
    obtain ⟨i,hi⟩ := hlib _ (h x)
    exact ⟨i,hi.symm⟩
  have hw := hF _ listed
  exact ⟨⟨hw.1,fun x => (hw.2 x).1⟩,fun x => (hw.2 x).2⟩

theorem weak_small (ad : AD) {C : Family} (h : WeakSelector C) : Small C := by
  obtain ⟨F,hF⟩ := h
  apply (em_of_ad ad _).resolve_right
  intro large
  obtain ⟨b⟩ := forked_exists ad (fun x _ => C x)
    (fun hs => large (hs.sub (fun _ hx => ⟨C,hx⟩)))
  let A := fun (S : Family) (x y : Real) =>
    (y = b.base ∧ ¬ S (after b.index x)) ∨ (∃ w, S w ∧ y = b.val w)
  have read (S : Family) (hs : InhabitedSet S) :
      ∃ v, S v ∧ F (A S) zeros = b.val v := by
    obtain ⟨w,hw⟩ := hs
    have ha : Admits C (A S) :=
      ⟨fun _ => b.val w,⟨fun _ _ _ _ => rfl,fun _ => .inr ⟨w,hw,rfl⟩⟩,
        fun _ => b.data_ok w⟩
    obtain ⟨online,win⟩ := hF _ ha
    rcases win zeros with ⟨e,_⟩|r
    · have eq := online _ _ _ (through_splice b.index zeros w)
      rcases win (splice b.index zeros w) with ⟨_,hn⟩|⟨v,_,ev⟩
      · rw [after_splice] at hn
        exact (hn hw).elim
      · rw [ev,e] at eq
        exact (b.separate v eq).elim
    · exact r
  apply ad_no_choice ad
  refine ⟨fun S w => S w ∧ F (A S) zeros = b.val w,
    read,fun _ _ h => h.1,fun _ _ _ h g => b.unique _ _ (h.2.symm.trans g.2)⟩

theorem selector_iff_small (dec : Tests) (ad : AD) (C : Family) :
    Selectable C ↔ Small C := by
  constructor
  · rintro ⟨F,h⟩
    exact weak_small ad (C := C) ⟨F,fun A ha => (h A ha).1⟩
  · exact small_selectable dec

end ResponseGames.Dispatch
