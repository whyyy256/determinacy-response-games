import ResponseGames.Probe

/-!
Two effective moves followed by an inert tail. No uniformization of
legal witnesses is silently included in the I-projection axiom.
-/
namespace ResponseGames

structure Protocol (I B : Type) where
  legal : I → B → Prop
  out : I → B → Real
  row : I → Strategy
  liftPlay : ∀ i y, ∃ b, legal i b ∧ out i b = against (row i) y

namespace Protocol

variable {I B : Type} (P : Protocol I B)

def LegalReply (g : I → B → Prop) : Prop :=
  Functional g ∧ ∀ i b, g i b → P.legal i b

def Refines (g : I → B → Prop) (t : Strategy) : Prop :=
  ∀ p, Follows 1 t p → ∃ i b, g i b ∧ P.out i b = p

def HasProjection : Prop := ∃ G, Selects P.LegalReply P.Refines G

/-- The witnesses to liftPlay, requested all at once. -/
def HasTable : Prop :=
  ∃ L : (I × Real) → B → Prop, Functional L ∧
    ∀ i y b, L (i,y) b → P.legal i b ∧ P.out i b = against (P.row i) y

def replay (L : (I × Real) → B → Prop) (R : Reply) (i : I) (b : B) : Prop :=
  ∃ y, R (P.row i) y ∧ L (i,y) b

theorem projection_with_table (hP : P.HasProjection) (hT : P.HasTable) :
    UniformProjection := by
  obtain ⟨L,hl,hl'⟩ := hT
  obtain ⟨G,hg⟩ := hP
  refine ⟨fun R t => Functional R ∧ G (P.replay L R) t, ?_⟩
  constructor
  · intro R hr
    have leg : P.LegalReply (P.replay L R) := by
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro i
        obtain ⟨y,hy⟩ := hr.1 (P.row i)
        obtain ⟨b,hb⟩ := hl.1 (i,y)
        exact ⟨b,y,hy,hb⟩
      · rintro i b c ⟨y,hy,hb⟩ ⟨z,hz,hc⟩
        have e := hr.2 _ _ _ hy hz
        subst z
        exact hl.2 _ _ _ hb hc
      · rintro i b ⟨y,_,hb⟩
        exact (hl' _ _ _ hb).1
    obtain ⟨t,ht⟩ := hg.total _ leg
    exact ⟨t,hr,ht⟩
  · rintro R t ⟨hr,ht⟩
    refine ⟨hr,fun p hp => ?_⟩
    obtain ⟨i,b,⟨y,hy,hb⟩,e⟩ := (hg.valid _ _ ht).2 p hp
    have eq := (hl' _ _ _ hb).2.symm.trans e
    have es : second p = y := by rw [← eq, against_II]
    refine ⟨P.row i,?_⟩
    rwa [es, and_iff_left eq]
  · exact fun _ _ _ ht hu => hg.unique _ _ _ ht.2 hu.2

theorem no_table (ad : AD) (hP : P.HasProjection) : ¬ P.HasTable :=
  fun hT => no_uniform_projection ad (P.projection_with_table hP hT)

def Determines (A : Real → Prop) : Prop :=
  (∃ i, ∀ b, P.legal i b → A (P.out i b)) ∨
  (∃ g, P.LegalReply g ∧ ∀ i b, g i b → ¬ A (P.out i b))

end Protocol

def CanSelect {I B : Type} (D : I → B → Prop) : Prop :=
  ∃ g, Functional g ∧ ∀ i b, g i b → D i b

/-- In particular, real-coded moves with real uniformization cannot work. -/
theorem no_small_protocol {I B : Type} (P : Protocol I B) (ad : AD)
    (u : ∀ D : (I × Real) → B → Prop, (∀ a, ∃ b, D a b) → CanSelect D) :
    ¬ P.HasProjection := by
  intro hP
  apply P.no_table ad hP
  let D := fun (a : I × Real) b =>
    P.legal a.1 b ∧ P.out a.1 b = against (P.row a.1) a.2
  obtain ⟨g,hg,hg'⟩ := u D (fun a => P.liftPlay a.1 a.2)
  exact ⟨g,hg,fun i y b => hg' (i,y) b⟩

/-- Choice failure furnished by any two-move protocol with projection. -/
theorem obstruction {I B : Type} (P : Protocol I B) (ad : AD) (hp : P.HasProjection) :
    ∃ D : (I × Real) → B → Prop, (∀ a, ∃ b, D a b) ∧ ¬ CanSelect D := by
  refine ⟨fun a b => P.legal a.1 b ∧ P.out a.1 b = against (P.row a.1) a.2,
    fun a => P.liftPlay a.1 a.2,?_⟩
  rintro ⟨g,hg,hg'⟩
  exact P.no_table ad hp ⟨g,hg,fun i y b => hg' (i,y) b⟩

end ResponseGames
