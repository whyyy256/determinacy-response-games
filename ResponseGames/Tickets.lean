import ResponseGames.Routing
import ResponseGames.Challenge

namespace ResponseGames.Tickets
open Dispatch

variable {E : Type} (π : E → Real)

def image (g : Real → E → Prop) : Family := fun y =>
  ∃ x e, g x e ∧ π e = y

/-- One selector on the range of each real-indexed family of tickets.
There is a single operation valid for all these families. -/
def LocalChoice : Prop :=
  (∀ y, ∃ e, π e = y) ∧
  ∃ pick : (Real → E → Prop) → Family → Real,
    ∀ g, Functional g → Template.Chooses (image π g) (pick g)

def game (onto : ∀ y, ∃ e, π e = y) : Protocol Real E where
  legal _ _ := True
  row i := decode i
  out i e := duel (decode i) (decode (π e))
  liftPlay i y := by
    obtain ⟨e,he⟩ := onto (encode (script y))
    refine ⟨e,trivial,?_⟩
    rw [he]
    apply duel_eq (against_I _ _)
    apply follows_encode
    have h := replay_right (against (decode i) y)
    rwa [against_II] at h

variable (onto : ∀ y, ∃ e, π e = y)

theorem decides (ad : AD) (A : Family) : (game π onto).Determines A := by
  rcases ad A with ⟨s,hs⟩|⟨t,ht⟩
  · exact .inl ⟨encode s,fun e _ => hs _ (recover (duel_left _ _))⟩
  · obtain ⟨e,he⟩ := onto (encode t)
    refine .inr ⟨fun _ b => b = e,⟨⟨fun _ => ⟨_,rfl⟩,
      fun _ _ _ a b => a.trans b.symm⟩,fun _ _ _ => trivial⟩,?_⟩
    rintro i b rfl
    apply ht
    change Follows 1 t (duel (decode i) (decode (π b)))
    rw [he]
    exact recover (duel_right _ _)

def target (g : Real → E → Prop) : Payoff :=
  fun x y => ∃ i e, g i e ∧ duel (decode i) (decode (π e)) = weave x y

theorem meets (ad : AD) {g : Real → E → Prop} (hg : Functional g) :
    ∃ f, Wins (target π g) f ∧ ∀ x, ∃ v, image π g v ∧ f x = Template.template v x := by
  have h (s : Strategy) : ∃ p, Follows 0 s p ∧ target π g (first p) (second p) := by
    obtain ⟨e,he⟩ := hg.1 (encode s)
    let p := duel (decode (encode s)) (decode (π e))
    refine ⟨p,recover (duel_left _ _),_,_,he,?_⟩
    exact ext_play (first_weave _ _).symm (second_weave _ _).symm
  obtain ⟨f,hf⟩ := online_of_meets ad h
  refine ⟨f,hf,fun x => ?_⟩
  obtain ⟨i,e,he,eq⟩ := hf.2 x
  have hl : Follows 1 (decode (π e)) (weave x (f x)) := eq ▸ duel_right _ _
  have hs := second_unique hl (asRule_spec (decode (π e)) x)
    (by rw [first_weave,first_weave])
  rw [second_weave,second_weave] at hs
  exact ⟨π e,⟨i,e,he,rfl⟩,hs⟩

theorem projection (dec : Tests) (ad : AD) (h : LocalChoice π) :
    (game π onto).HasProjection := by
  obtain ⟨pick,hp⟩ := h.2
  let F := fun g => Template.select dec (image π g) (pick g) (target π g)
  refine ⟨fun g t => (game π onto).LegalReply g ∧ t = F g,?_⟩
  constructor
  · exact fun _ hg => ⟨_,hg,rfl⟩
  · rintro g _ ⟨hg,rfl⟩
    refine ⟨hg,?_⟩
    intro p ht
    obtain ⟨f,hf,uses⟩ := meets π ad hg.1
    obtain ⟨i,e,he,eq⟩ := Template.select_spec dec ad (hp g hg.1) hf uses p ht
    exact ⟨i,e,he,eq.trans (ext_play (first_weave _ _) (second_weave _ _))⟩
  · exact fun _ _ _ a b => a.2.trans b.2.symm

theorem realize (dec : Tests) (ad : AD) (h : LocalChoice π) :
    ∃ P : Protocol Real E, P.HasProjection ∧ ∀ A, P.Determines A :=
  ⟨game π h.1,projection π h.1 dec ad h,decides π h.1 ad⟩

end ResponseGames.Tickets
