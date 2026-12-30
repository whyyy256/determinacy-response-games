import ResponseGames.Least

/-!
A choice-free maximal stage for an explicitly specified inflationary
operation on binary relations. There is no monotonicity hypothesis.
The proof by towers also gives induction for invariants preserved
under unions of chains.
-/
namespace ResponseGames.Tower

variable {X Y : Type}

abbrev Rel (X Y : Type) := X → Y → Prop

def Sub (a b : Rel X Y) : Prop := ∀ x y, a x y → b x y

theorem Sub.refl (a : Rel X Y) : Sub a a := fun _ _ h => h

theorem Sub.trans {a b c : Rel X Y} (h : Sub a b) (g : Sub b c) : Sub a c :=
  fun x y u => g x y (h x y u)

theorem Sub.antisymm {a b : Rel X Y} (h : Sub a b) (g : Sub b a) : a = b := by
  funext x y
  exact propext ⟨h x y,g x y⟩

def join (U : Rel X Y → Prop) : Rel X Y := fun x y => ∃ a, U a ∧ a x y

theorem into {U : Rel X Y → Prop} {a} (ha : U a) : Sub a (join U) :=
  fun _ _ h => ⟨a,ha,h⟩

def Chain (U : Rel X Y → Prop) := ∀ a b, U a → U b → Sub a b ∨ Sub b a

variable (F : Rel X Y → Rel X Y)

/-- Starting from the empty union, close under F and unions. -/
inductive Stage : Rel X Y → Prop where
  | step {a} : Stage a → Stage (F a)
  | limit (U : Rel X Y → Prop) : (∀ a, U a → Stage a) → Stage (join U)

def ClosedBefore (a : Rel X Y) :=
  ∀ b, Stage F b → Sub b a → ¬ Sub a b → Sub (F b) a

variable (em : ∀ p : Prop, p ∨ ¬p) (inc : ∀ a, Sub a (F a))

include em inc in
theorem compare {a : Rel X Y} (ha : ClosedBefore F a) {b} (hb : Stage F b) :
    Sub b a ∨ Sub (F a) b := by
  induction hb with
  | @step b hb ih =>
    rcases ih with l|r
    · rcases em (Sub a b) with g|g
      · rw [Sub.antisymm l g]
        exact .inr (Sub.refl _)
      · exact .inl (ha b hb l g)
    · exact .inr (r.trans (inc _))
  | limit U _ ih =>
    rcases em (∃ b, U b ∧ Sub (F a) b) with ⟨b,hb,l⟩|hn
    · exact .inr (l.trans (into hb))
    · left
      rintro x y ⟨b,hb,h⟩
      exact ((ih b hb).resolve_right (fun r => hn ⟨b,hb,r⟩)) x y h

include em inc in
theorem closed {a : Rel X Y} (ha : Stage F a) : ClosedBefore F a := by
  induction ha with
  | @step a _ ih =>
    intro b hb _ hn
    have h := (compare F em inc ih hb).resolve_right hn
    rcases em (Sub a b) with h'|h'
    · rw [Sub.antisymm h h']
      exact Sub.refl _
    · exact (ih b hb h h').trans (inc a)
  | limit U _ ih =>
    intro b hb _ hn
    have ex : ∃ a, U a ∧ ¬ Sub a b := by
      apply (em _).resolve_right
      intro h
      apply hn
      rintro x y ⟨a,ha,e⟩
      exact ((em (Sub a b)).resolve_right (fun g => h ⟨a,ha,g⟩)) x y e
    obtain ⟨a,ha,g⟩ := ex
    have l := (compare F em inc (ih a ha) hb).resolve_right
      (fun l => g ((inc a).trans l))
    exact (ih a ha b hb l g).trans (into ha)

include em inc in
theorem stages_chain : Chain (Stage F) := by
  intro a b ha hb
  rcases compare F em inc (closed F em inc hb) ha with l|l
  · exact .inl l
  · exact .inr ((inc _).trans l)

include em inc in
theorem maximal (P : Rel X Y → Prop) (step : ∀ a, P a → P (F a))
    (lim : ∀ U, Chain U → (∀ a, U a → P a) → P (join U)) :
    ∃ a, P a ∧ Sub (F a) a := by
  have all {a} (ha : Stage F a) : P a := by
    induction ha with
    | step _ ih => exact step _ ih
    | limit U h ih =>
      exact lim U (fun a b e f => stages_chain F em inc a b (h a e) (h b f)) ih
  have top : Stage F (join (Stage F)) := Stage.limit _ (fun _ h => h)
  exact ⟨_,all top,into (Stage.step top)⟩

end ResponseGames.Tower
