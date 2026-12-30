import ResponseGames.Tickets

namespace ResponseGames.Tickets
open Dispatch

variable {I B : Type} (P : Protocol I B)

/-- A ticket for y is a reply guaranteeing the tagged script for y. -/
abbrev Ticket := {z : Real × (I → B → Prop) //
  P.LegalReply z.2 ∧ ∀ i b, z.2 i b → second (P.out i b) = tag z.1}

def value (e : Ticket P) := e.val.1
def acts (e : Ticket P) := e.val.2

def alternative (g : Real → Ticket P → Prop) (x : Real) (i : I) (b : B) :=
  ∃ e, g x e ∧ acts P e i b

def streamGraph (g : Real → Ticket P → Prop) (x y : Real) :=
  ∃ e, g x e ∧ value P e = y

theorem streams {g : Real → Ticket P → Prop} (h : Functional g) :
    Functional (streamGraph P g) := by
  constructor
  · intro x
    obtain ⟨e,he⟩ := h.1 x
    exact ⟨_,e,he,rfl⟩
  · rintro x _ _ ⟨e,he,rfl⟩ ⟨e',he',rfl⟩
    exact congrArg (value P) (h.2 _ _ _ he he')

theorem focus (dec : Tests) {g : Real → Ticket P → Prop} (h : Functional g) (x : Real) :
    P.Focus zeros (tag (graphRead dec (streamGraph P g) x)) (alternative P g x) := by
  obtain ⟨e,he,eq⟩ := graphRead_mem dec (streams P h) x
  have same : alternative P g x = acts P e := by
    funext i b
    apply propext
    constructor
    · rintro ⟨e',he',ha⟩
      have t := h.2 _ _ _ he he'
      subst e'
      exact ha
    · exact fun ha => ⟨e,he,ha⟩
  rw [same,← eq]
  exact ⟨e.property.1,fun i b hb n _ => congrFun (e.property.2 i b hb) n⟩

theorem extract (dec : Tests) (ad : AD) (pr : P.HasProjection)
    (all : ∀ y, P.Determines (avoidScript y)) : LocalChoice (value P) := by
  constructor
  · intro y
    obtain ⟨g,hg,h⟩ := (P.forces_script ad _).mp (all (tag y))
    exact ⟨⟨(y,g),hg,h⟩,rfl⟩
  obtain ⟨G,hG⟩ := pr
  obtain ⟨base,hb,hb'⟩ := (P.forces_script ad _).mp (all zeros)
  have baseline : P.Focus zeros zeros base :=
    ⟨hb,fun i b he n _ => congrFun (hb' _ _ he) n⟩
  let v := fun g => graphRead dec (streamGraph P g)
  let mix := fun g (S : Family) => P.mix base (alternative P g) 0 (fun x => S (v g x))
  let read := fun g S y => ∃ t, G (mix g S) t ∧ readOut t = y
  refine ⟨fun g => graphRead dec (read g),?_⟩
  intro g hg
  have func : Functional (read g) := by
    constructor
    · intro S
      have leg := P.mix_legal ad hb (fun x => (focus P dec hg x).1)
        (n := 0) (S := fun x => S (v g x))
      obtain ⟨t,ht⟩ := hG.total _ leg
      exact ⟨_,t,ht,rfl⟩
    · rintro S _ _ ⟨t,ht,rfl⟩ ⟨u,hu,rfl⟩
      exact congrArg readOut (hG.unique _ _ _ ht hu)
  rintro S ⟨_,⟨x,e,he,rfl⟩,hs⟩
  obtain ⟨t,ht,eq⟩ := graphRead_mem dec func S
  have hit : InhabitedSet (fun w => S (v g w)) := by
    have z := (streams P hg).2 x _ _ (show streamGraph P g x (value P e) from ⟨e,he,rfl⟩)
      (graphRead_mem dec (streams P hg) x)
    exact ⟨x,(congrArg S z).mp hs⟩
  have hz : first (readPlay t) = zeros := by
    funext n
    unfold first readPlay
    rw [run_spec,ite_eq_right (by simp)]
    rfl
  obtain ⟨w,hw,heq⟩ := P.mix_read (n := 0) baseline (focus P dec hg)
    (fun _ => Nat.one_ne_zero) hit (hG.valid _ _ ht).2 (readPlay_spec t) hz
  have ey : readOut t = v g w := congrArg tail heq
  dsimp only
  rw [← eq,ey]
  obtain ⟨z,hz',e'⟩ := graphRead_mem dec (streams P hg) w
  exact ⟨⟨w,z,hz',e'⟩,hw⟩

/-- No bound on either move set. A protocol passing all script tests
is enough to construct one preserving every game with real openings. -/
theorem classification (dec : Tests) (ad : AD) :
    ((∃ (I B : Type) (P : Protocol I B), P.HasProjection ∧
      ∀ y, P.Determines (avoidScript y)) ↔ ∃ (E : Type) (π : E → Real), LocalChoice π) ∧
    ((∃ (E : Type) (π : E → Real), LocalChoice π) ↔
      ∃ (B : Type) (P : Protocol Real B), P.HasProjection ∧ ∀ A, P.Determines A) := by
  constructor
  · constructor
    · rintro ⟨_,_,Q,pr,h⟩
      exact ⟨_,_,extract Q dec ad pr h⟩
    · rintro ⟨E,π,h⟩
      obtain ⟨Q,pr,hd⟩ := realize π dec ad h
      exact ⟨_,_,Q,pr,fun _ => hd _⟩
  · constructor
    · rintro ⟨E,π,h⟩
      obtain ⟨Q,hQ⟩ := realize π dec ad h
      exact ⟨_,Q,hQ⟩
    · rintro ⟨_,Q,pr,h⟩
      exact ⟨_,_,extract Q dec ad pr (fun y => h _)⟩

end ResponseGames.Tickets
