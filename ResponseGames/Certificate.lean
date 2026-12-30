import ResponseGames.Scale

/-! Present the guide obstruction using a local truth table. The
presentation uses a single existential set of reals and a matrix
involving only quantifiers over reals and finite codes. -/
namespace ResponseGames.Tree

abbrev Presentation := List Real → Option Real
abbrev Table := List Real → Bool → List Real → Prop

/-- The presentation remembers the first leaf even beyond termination. -/
def atPath : Tree → List Real → Tree
  | T,[] => T
  | .leaf p,_::_ => .leaf p
  | .node f,x::xs => atPath (f x) xs
termination_by structural _ h => h

def label : Tree → Option Real
  | .leaf p => some p
  | .node _ => none

def present (T : Tree) : Presentation := fun h => (T.atPath h).label

theorem append_one (T : Tree) (h : List Real) (x : Real) :
    T.atPath (h ++ [x]) = (T.atPath h).atPath [x] := by
  induction h generalizing T with
  | nil => rfl
  | cons y h ih =>
    cases T with
    | leaf => rfl
    | node f => exact ih (f y)

def equation (P : Presentation) (B : Table) (h : List Real) (a : Bool) (c : List Real) :=
  match P h with
  | some p => degrees.target a p c
  | none => ∃ x z, ¬ B (h ++ [x]) (!a) (z::c)

def Certificate (P : Presentation) (B : Table) :=
  ∀ h a c, B h a c ↔ equation P B h a c

def table (T : Tree) : Table := fun h a c => (T.atPath h).positive degrees a c

theorem cert (T : Tree) : Certificate T.present T.table := by
  intro h a c
  unfold equation present table
  simp only [append_one]
  cases T.atPath h <;> rfl

theorem table_unique (T : Tree) {B} (hb : Certificate T.present B) : B = T.table := by
  have aux (t : Tree) (h : List Real) (e : T.atPath h = t) :
      ∀ a c, B h a c ↔ t.positive degrees a c := by
    induction t generalizing h with
    | leaf p =>
      intro a c
      rw [hb]
      unfold equation present
      rw [e]
      rfl
    | node f ih =>
      intro a c
      rw [hb]
      unfold equation present
      rw [e]
      have he (x) : T.atPath (h ++ [x]) = f x := by rw [append_one,e]; rfl
      change (∃ x z, ¬ B (h ++ [x]) (!a) (z::c)) ↔ _
      simp only [fun x => ih x _ (he x)]
      rfl
  funext h a c
  exact propext (aux _ h rfl a c)

def accepts (P : Presentation) (B : Table) (h : List Real) (a : Bool)
    (c : List Real) (action : Option (Real × Real)) : Prop :=
  match P h with
  | some _ => True
  | none =>
    match action with
    | none => ¬ B h a c
    | some (x,z) => ¬ B (h ++ [x]) (!a) (z::c)

theorem shift_requirement (T : Tree) (h : List Real) (a : Bool) (c : List Real) (w) :
    T.requirement degrees h a c w ↔ (T.atPath h).requirement degrees [] a c w := by
  induction h generalizing T with
  | nil => rfl
  | cons x h ih =>
    cases T with
    | leaf => rfl
    | node f => exact ih (f x)

theorem accepts_iff (em : ∀ P : Prop, P ∨ ¬P) (T : Tree) (h : List Real) (a : Bool) (c : List Real) (w) :
    accepts T.present T.table h a c w ↔ T.requirement degrees h a c w := by
  rw [shift_requirement]
  unfold accepts present table
  cases w with
  | none =>
    cases T.atPath h with
    | leaf => rfl
    | node f =>
      change (¬ ∃ x z, ¬ (f x).positive degrees (!a) (z::c)) ↔
        ∀ x z, (f x).positive degrees (!a) (z::c)
      exact ⟨fun hn x z => (em _).resolve_right (fun e => hn ⟨x,z,e⟩),
        fun h ⟨x,z,e⟩ => e (h x z)⟩
  | some v =>
    rcases v with ⟨x,z⟩
    simp only [append_one]
    cases T.atPath h <;> rfl

def presented (P : Presentation) (x y : Real) :=
  let z := contexts.get x
  ∃ B : Table, Certificate P B ∧ accepts P B z.1 z.2.1 z.2.2 (instructionCode.get y)

theorem eq_instructions (em : ∀ P : Prop, P ∨ ¬P) (T : Tree) : presented T.present = T.instructions := by
  funext x y
  apply propext
  constructor
  · rintro ⟨B,hb,h⟩
    rw [table_unique T hb] at h
    exact (accepts_iff em T _ _ _ _).mp h
  · exact fun h => ⟨_,cert T,(accepts_iff em T _ _ _ _).mpr h⟩

end ResponseGames.Tree

namespace ResponseGames.Tree

/-- Positive occurrences only of G, the graph of a total presentation.
On a functional graph the existential presentation must be the true one. -/
def fromGraph (G : List Real → Option Real → Prop) (x y : Real) :=
  ∃ P : Presentation, (∀ h, G h (P h)) ∧ presented P x y

theorem fromGraph_eq (em : ∀ P : Prop, P ∨ ¬P) {T : Tree}
    {G : List Real → Option Real → Prop} (graph : ∀ h o, G h o ↔ T.present h = o) :
    fromGraph G = T.instructions := by
  rw [← eq_instructions em]
  funext x y
  apply propext
  constructor
  · rintro ⟨P,hg,h⟩
    have he : T.present = P := funext fun u => (graph _ _).mp (hg u)
    rwa [he]
  · exact fun h => ⟨T.present,fun _ => (graph _ _).mpr rfl,h⟩

theorem graph_obstruction (dec : Tests) (ad : AD) {T : Tree}
    {G : List Real → Option Real → Prop} (graph : ∀ h o, G h o ↔ T.present h = o)
    (proj : T.ProjectsBoth) :
    (∀ x, ∃ y, fromGraph G x y) ∧
    (¬ ∃ f : Real → Real, ∀ x, fromGraph G x (f x)) ∧
    ¬ Nonempty (FiberScale (fromGraph G)) := by
  rw [fromGraph_eq dec.em graph]
  have h := intrinsic dec ad proj
  exact ⟨h.1,h.2,no_scale dec ad proj⟩

end ResponseGames.Tree

namespace ResponseGames.Tree

def rejects (P : Presentation) (x y : Real) :=
  let z := contexts.get x
  ∃ B : Table, Certificate P B ∧ ¬ accepts P B z.1 z.2.1 z.2.2 (instructionCode.get y)

theorem rejects_iff (em : ∀ P : Prop, P ∨ ¬P) (T : Tree) (x y : Real) :
    rejects T.present x y ↔ ¬ T.instructions x y := by
  constructor
  · rintro ⟨B,hb,h⟩ hx
    rw [table_unique T hb] at h
    exact h ((accepts_iff em T _ _ _ _).mpr hx)
  · exact fun hn => ⟨_,cert T,fun h => hn ((accepts_iff em T _ _ _ _).mp h)⟩

end ResponseGames.Tree
