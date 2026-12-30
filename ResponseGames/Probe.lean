import ResponseGames.Shift

/-!
Responses in Martin's two-move protocol. I announces a strategy s,
then II supplies a stream y, determining the play against s. Functions
whose construction could hide choice are represented by their graphs.
-/
namespace ResponseGames

abbrev Reply := Strategy → Real → Prop

def Functional {α β : Type} (R : α → β → Prop) : Prop :=
  (∀ a, ∃ b, R a b) ∧ (∀ a b c, R a b → R a c → b = c)

def Hits (R : Reply) (p : Real) : Prop :=
  ∃ s, R s (second p) ∧ against s (second p) = p

def Projects (R : Reply) (t : Strategy) : Prop :=
  ∀ p, Follows 1 t p → Hits R p

theorem pointwise (ad : AD) (R : Reply) (hR : Functional R) :
    ∃ t, Projects R t := by
  rcases ad (fun p => ¬ Hits R p) with ⟨s,hs⟩ | ⟨t,ht⟩
  · obtain ⟨y,hy⟩ := hR.1 s
    apply False.elim
    apply hs (against s y) (against_I s y)
    exact ⟨s,by rwa [against_II],by rw [against_II]⟩
  · refine ⟨t,fun p hp => ?_⟩
    exact (em_of_ad ad _).resolve_right (ht p hp)

def zeros : Real := fun _ => 0
def tail (x : Real) : Real := fun n => x (n+1)
def tag (x : Real) : Real
  | 0 => 1
  | n+1 => x n

@[simp] theorem untag (x : Real) : tail (tag x) = x := rfl

def sample (s : Strategy) : Real := tail (first (against s zeros))

/-- Query s once along the zero branch. If the sampled real belongs
to S, send it on a branch with first II digit 1. -/
def probe (S : Family) : Reply := fun s y =>
  (S (sample s) ∧ y = tag (sample s)) ∨ (¬ S (sample s) ∧ y = zeros)

theorem probe_functional (em : ∀ P : Prop, P ∨ ¬P) (S : Family) :
    Functional (probe S) := by
  constructor
  · intro s
    exact (em (S (sample s))).elim
      (fun h => ⟨_,.inl ⟨h,rfl⟩⟩) (fun h => ⟨_,.inr ⟨h,rfl⟩⟩)
  · rintro s u v (⟨hu,rfl⟩|⟨hu,rfl⟩) (⟨hv,rfl⟩|⟨hv,rfl⟩)
    · rfl
    · exact (hv hu).elim
    · exact (hu hv).elim
    · rfl

/-- Branch on II's first digit. This is a strategy on all positions. -/
def fork (p w : Real) : Strategy := fun n z =>
  if n = 0 then p 0 else if z 1 = 0 then w (n/2 - 1) else p n

theorem fork_sample (p w : Real) : sample (fork p w) = w := by
  let s := fork p w
  funext i
  change against s zeros (2*(i+1)) = w i
  have e : against s zeros 1 = 0 := congrFun (against_II s zeros) 0
  have pos : 1 < 2*(i+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.lt_add_left _ (by decide)
  rw [against_I s zeros _ (by simp)]
  unfold s fork
  rw [ite_eq_right (Nat.ne_of_gt (Nat.lt_trans (by decide : 0 < 1) pos))]
  change (if cut (against s zeros) (2*(i+1)) 1 = 0 then _ else _) = _
  unfold cut
  rw [ite_eq_left pos, e, ite_eq_left rfl, Nat.mul_div_cancel_left _ (by decide), Nat.add_sub_cancel]

theorem fork_tracks {p : Real} (h : p 1 = 1) (w : Real) : Follows 0 (fork p w) p := by
  intro n hn
  unfold fork
  by_cases e : n = 0
  · subst n; rfl
  · have pos : 1 < n := by
      rcases Nat.lt_or_ge 1 n with h'|h'
      · exact h'
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h' with hn'|hn'
        · exact (e hn').elim
        · rw [hn'] at hn; exact (absurd hn (by decide))
    unfold cut
    rw [ite_eq_right e, ite_eq_left pos, h, ite_eq_right (by decide)]

theorem project_member {S : Family} {w} (hw : S w) :
    Projects (probe S) (script (tag w)) := by
  intro p hp
  have he : second p = tag w := by
    funext n
    unfold second
    rw [hp _ (by simp)]
    exact congrArg (tag w) (half_odd n)
  refine ⟨fork p w, .inl ?_, against_eq (fork_tracks (congrFun he 0) w)⟩
  rw [fork_sample]
  exact ⟨hw,he⟩

/-- Fixed input used to read a witness from any projected strategy. -/
def readPlay (t : Strategy) : Real := run (fun n p => if n%2 = 1 then t n p else 0)
def readOut (t : Strategy) : Real := tail (second (readPlay t))

theorem readPlay_spec (t : Strategy) : Follows 1 t (readPlay t) := by
  intro n hn
  unfold readPlay
  rw [run_spec, ite_eq_left hn]

theorem readPlay_zero (t : Strategy) : readPlay t 0 = 0 := by
  unfold readPlay
  rw [run_spec, ite_eq_right (by decide)]

theorem forced_tag {S : Family} (hs : InhabitedSet S) {t : Strategy}
    (ht : Projects (probe S) t) {p : Real} (hp : Follows 1 t p) :
    S (tail (second p)) := by
  obtain ⟨s,h,e⟩ := ht p hp
  rcases h with ⟨hw,hy⟩ | ⟨_,hy⟩
  · rw [hy,untag]; exact hw
  obtain ⟨w,hw⟩ := hs
  let x : Real := fun i => if i = 0 then p 0 else w (i-1)
  obtain ⟨q,hq,hx⟩ := play_II t x
  have same : q 0 = p 0 := congrFun hx 0
  have sameCut : cut q 1 = cut p 1 := by
    funext i
    by_cases hi : i = 0
    · subst i; exact same
    · simp [cut, Nat.lt_one_iff, hi]
  have hzero : q 1 = 0 := by
    rw [hq 1 rfl, sameCut, ← hp 1 rfl]
    exact congrFun hy 0
  obtain ⟨u,hu,eu⟩ := ht q hq
  rcases hu with ⟨_,h'⟩|⟨hn,h'⟩
  · have hone : q 1 = 1 := congrFun h' 0
    exact (Nat.zero_ne_one (hzero.symm.trans hone)).elim
  · rw [h'] at eu
    have xt : tail x = w := by
      funext i
      simp [tail,x]
    apply False.elim
    apply hn
    unfold sample
    rwa [eu,hx,xt]

theorem read_member {S : Family} (hs : InhabitedSet S) {t : Strategy}
    (ht : Projects (probe S) t) : S (readOut t) :=
  forced_tag hs ht (readPlay_spec t)

end ResponseGames

namespace ResponseGames

/-- A partial function graph defined at least on the specified domain. -/
structure Selects {α β : Type} (D : α → Prop) (P : α → β → Prop)
    (G : α → β → Prop) : Prop where
  total : ∀ a, D a → ∃ b, G a b
  valid : ∀ a b, G a b → D a ∧ P a b
  unique : ∀ a b c, G a b → G a c → b = c

def UniformProjection : Prop :=
  ∃ G, Selects (fun R : Reply => Functional R) Projects G

def ProbeProjection : Prop :=
  ∃ G, Selects InhabitedSet (fun S => Projects (probe S)) G

theorem probe_iff_choice : ProbeProjection ↔ ChoiceR := by
  constructor
  · rintro ⟨G,hG⟩
    refine ⟨fun S w => ∃ t, G S t ∧ readOut t = w, ?_⟩
    constructor
    · intro S hs
      obtain ⟨t,ht⟩ := hG.total S hs
      exact ⟨_,t,ht,rfl⟩
    · rintro S _ ⟨t,ht,rfl⟩
      obtain ⟨hs,h⟩ := hG.valid _ _ ht
      exact read_member hs h
    · rintro S _ _ ⟨t,ht,rfl⟩ ⟨u,hu,rfl⟩
      exact congrArg readOut (hG.unique _ _ _ ht hu)
  · rintro ⟨C,hC⟩
    refine ⟨fun S t => ∃ w, C S w ∧ script (tag w) = t, ?_⟩
    constructor
    · intro S hs
      obtain ⟨w,hw⟩ := hC.total S hs
      exact ⟨_,w,hw,rfl⟩
    · rintro S _ ⟨w,hw,rfl⟩
      have m := hC.mem _ _ hw
      exact ⟨⟨w,m⟩,project_member m⟩
    · rintro S _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
      rw [hC.unique _ _ _ hu hv]

theorem uniform_to_probe (em : ∀ P : Prop, P ∨ ¬P) :
    UniformProjection → ProbeProjection := by
  rintro ⟨G,h⟩
  refine ⟨fun S t => InhabitedSet S ∧ G (probe S) t, ?_⟩
  constructor
  · intro S hs
    obtain ⟨t,ht⟩ := h.total _ (probe_functional em S)
    exact ⟨t,hs,ht⟩
  · exact fun _ _ ht => ⟨ht.1,(h.valid _ _ ht.2).2⟩
  · exact fun _ _ _ ht hu => h.unique _ _ _ ht.2 hu.2

theorem no_uniform_projection (ad : AD) : ¬ UniformProjection :=
  fun h => ad_no_choice ad (probe_iff_choice.mp (uniform_to_probe (em_of_ad ad) h))

end ResponseGames
