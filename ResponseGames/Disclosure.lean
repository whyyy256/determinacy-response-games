import ResponseGames.Minimum

namespace ResponseGames.Tree

/-- After the opening i, the subtree is controlled first by II.
A test may look at the opening as well as the output. -/
def DecidesWith (f : Real → Tree) (A : Real → Family) : Prop :=
  (∃ i s, (f i).forces false s (A i)) ∨
  (∃ g : Real → Policy, ∀ i, (f i).forces true (g i) (fun p => ¬ A i p))

/-- II can force a tagged output uniformly in its payload. -/
def Tagged (f : Real → Tree) : Prop :=
  ∃ L : Real → Real → Policy, ∀ w i,
    (f i).forces true (L w i) (fun p => second p = tag w)

theorem tagged_of_lift {f : Real → Tree} (h : (node f).LiftsBoth) : Tagged f := by
  obtain ⟨L,hL⟩ := h
  exact ⟨fun w i => follow (L true (script (tag w))) i,
    fun w i => mono (hL true (script (tag w)) i) (fun _ hp => script_eq hp)⟩

def Captures (read : Real → Real) (S : Family) (p : Real) : Prop :=
  (∃ w, S w ∧ second p = tag w) ∨ (p 1 = 0 ∧ ¬ S (read (first p)))

def Rich (read : Real → Real) : Prop := ∀ a w, ∃ x, x 0 = a ∧ read x = w

theorem extract {read : Real → Real} (rich : Rich read) {S} (hs : InhabitedSet S)
    {t : Strategy} (all : ∀ p, Follows 1 t p → Captures read S p) :
    S (readOut t) := by
  rcases all _ (readPlay_spec t) with ⟨w,hw,e⟩|⟨h0,_⟩
  · unfold readOut
    rwa [e,untag]
  obtain ⟨w,hw⟩ := hs
  obtain ⟨x,hx,hr⟩ := rich (readPlay t 0) w
  obtain ⟨p,hp,e⟩ := play_II t x
  have same : Through (first p) (first (readPlay t)) 0 := by
    intro n hn
    rw [Nat.eq_zero_of_le_zero hn,e]
    exact hx
  have he : p 1 = 0 := (causal_II hp (readPlay_spec t) same).trans h0
  rcases all p hp with ⟨v,_,hv⟩|⟨_,hn⟩
  · exact (Nat.zero_ne_one (he.symm.trans (congrFun hv 0))).elim
  · rw [e,hr] at hn
    exact (hn hw).elim

/-- II cannot pin even one rich observable of the I stream to a
function of the opening while also forcing a zero first reply. -/
theorem no_pin (dec : Tests) (ad : AD) {f : Real → Tree}
    (proj : (node f).ProjectsBoth) (lift : Tagged f) {read} (rich : Rich read)
    (z : Real → Real) (g : Real → Policy)
    (h : ∀ i, (f i).forces true (g i) (fun p => p 1 = 0 ∧ read (first p) = z i)) :
    False := by
  obtain ⟨φ,hφ⟩ := proj
  obtain ⟨L,hL⟩ := lift
  letI := dec
  let mix := fun S : Family => assemble zeros fun i =>
    if S (z i) then L (z i) i else g i
  have hm (S : Family) : (node f).forces false (mix S) (Captures read S) := by
    intro i
    change (f i).forces true (if S (z i) then L (z i) i else g i) _
    by_cases he : S (z i)
    · rw [ite_eq_left he]
      exact mono (hL _ _) (fun _ hp => .inl ⟨_,he,hp⟩)
    · rw [ite_eq_right he]
      exact mono (h i) (fun _ hp => .inr ⟨hp.1,fun e => he (hp.2 ▸ e)⟩)
  let w := fun S => readOut (φ true (mix S))
  apply ad_no_choice ad
  refine ⟨fun S r => InhabitedSet S ∧ r = w S,?_⟩
  constructor
  · exact fun _ hs => ⟨_,hs,rfl⟩
  · rintro S _ ⟨hs,rfl⟩
    exact extract rich hs (hφ true _ _ (hm S))
  · exact fun _ _ _ a b => a.2.trans b.2.symm

/-- The root announcement fixes the projected I strategy, no matter
what policy I uses later. -/
def Committed (f : Real → Tree) (row : Real → Strategy) : Prop :=
  ∀ i s P, (f i).forces false s P → ∀ p, Follows 0 (row i) p → P p

def discrepancy (read : Real → Real) (row : Real → Strategy) (i p : Real) : Prop :=
  ¬ (p 1 = 0 ∧ read (first p) = read (first (against (row i) zeros)))

theorem disclosure (dec : Tests) (ad : AD) {f : Real → Tree}
    (proj : (node f).ProjectsBoth) (lift : Tagged f)
    {row} (com : Committed f row) {read} (rich : Rich read) :
    ¬ DecidesWith f (discrepancy read row) := by
  rintro (⟨i,s,h⟩|⟨g,hg⟩)
  · exact com i s _ h _ (against_I _ zeros) ⟨congrFun (against_II _ zeros) 0,rfl⟩
  · exact no_pin dec ad proj lift rich (fun i => read (first (against (row i) zeros)))
      g (fun i => mono (hg i) (fun _ h => (em_of_ad ad _).resolve_right h))

def afterFirst (ok : Real → Real → Bool) (i : Real) : Tree :=
  node fun b => node fun c => leaf (triple ok i b c)

theorem committed (ok : Real → Real → Bool) (em : ∀ P : Prop, P ∨ ¬P) (h : Missing ok) :
    Committed (afterFirst ok) decode := by
  intro i s P hP p hp
  obtain ⟨r,j,e⟩ := Challenge.left ok em h i (fun r j => s [weave r j]) p hp
  have he : P (triple ok i (weave r j) (s [weave r j])) := hP (weave r j)
  unfold triple at he
  rwa [first_weave,second_weave,e] at he

theorem tail_rich : Rich tail := by
  intro a w
  refine ⟨Challenge.keep a (tag w),rfl,?_⟩
  rfl

theorem separation (dec : Tests) (ad : AD) (hu : ¬ UniformReal) :
    ∃ f : Real → Tree, (node f).ProjectsBoth ∧ (node f).LiftsBoth ∧
      (∀ A, (node f).Decides A) ∧ ¬ DecidesWith f (discrepancy tail decode) := by
  obtain ⟨ok,h⟩ := missing_of_failure dec hu
  have pr := triple_projection ok (em_of_ad ad) h
  have l := triple_lift ok
  exact ⟨afterFirst ok,pr,l,fun A => (decides_iff pr l A).mpr (ad A),
    disclosure dec ad pr (tagged_of_lift l) (committed ok (em_of_ad ad) h) tail_rich⟩

end ResponseGames.Tree
