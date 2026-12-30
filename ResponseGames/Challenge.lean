import ResponseGames.Guard
import ResponseGames.Loss
import ResponseGames.Least

namespace ResponseGames

def duel (s t : Strategy) : Real :=
  run fun n z => if n%2 = 0 then s n z else t n z

theorem duel_left (s t : Strategy) : Follows 0 s (duel s t) :=
  fun n hn => (run_spec _ n).trans (ite_eq_left hn)

theorem duel_right (s t : Strategy) : Follows 1 t (duel s t) :=
  fun n hn => (run_spec _ n).trans
    (ite_eq_right (fun h => Nat.zero_ne_one (h.symm.trans hn)))

theorem duel_eq {s t : Strategy} {p} (hs : Follows 0 s p) (ht : Follows 1 t p) :
    duel s t = p := by
  funext n
  induction n using byEarlier with
  | step i ih =>
    have e := cut_congr ih
    rcases Nat.mod_two_eq_zero_or_one i with h|h
    · rw [duel_left _ _ i h,hs i h,e]
    · rw [duel_right _ _ i h,ht i h,e]

theorem replay_left (p : Real) : Follows 0 (script (first p)) p := by
  intro n hn
  unfold script first
  rw [even_index hn]

theorem replay_right (p : Real) : Follows 1 (script (second p)) p := by
  intro n hn
  unfold script second
  rw [odd_index hn]

theorem recover {k s p} (h : Follows k (decode (encode s)) p) : Follows k s p :=
  fun n hn => (h n hn).trans (encode_spec s n p)

theorem opening {s p} (h : Follows 0 s p) : p 0 = s 0 zeros := by
  have e : cut p 0 = zeros := by funext; simp [cut, zeros]
  rw [h 0 rfl,e]

namespace Challenge
variable {J : Type} (ok : J → Real → Bool)

def Gap : Prop :=
  (∀ j, ∃ w, ok j w = true) ∧ ¬ ∃ f : J → Real, ∀ j, ok j (f j) = true

def keep (a : Nat) (x : Real) : Real
  | 0 => a
  | n+1 => x (n+1)

def revise (i c : Real) (j : J) : Strategy :=
  if c 0 = 0 then decode i
  else if ok j (first (tail c)) then
    script (keep (decode i 0 zeros) (second (tail c)))
  else decode i

/-- The second move is the pair (r,j). -/
def out (i r : Real) (j : J) (c : Real) := duel (revise ok i c j) (decode r)

theorem head (i r : Real) (j : J) (c : Real) : out ok i r j c 0 = decode i 0 zeros := by
  unfold out
  rw [opening (duel_left _ _)]
  unfold revise
  split
  · rfl
  · split <;> rfl

theorem reply (i r : Real) (j j' : J) (c c' : Real) :
    out ok i r j c 1 = out ok i r j' c' 1 := by
  have e : Through (first (out ok i r j c)) (first (out ok i r j' c')) 0 := by
    intro n hn
    rw [Nat.eq_zero_of_le_zero hn]
    exact (head ok i r j c).trans (head ok i r j' c').symm
  exact causal_II (duel_right _ _) (duel_right _ _) e

def anchor (a : Nat) := encode (script (fun _ => a))

def project (g : Real → Real) : Strategy :=
  fun n z => decode (g (anchor (z 0))) n z

theorem project_spec (g : Real → Real) {p} (hp : Follows 1 (project g) p) :
    Follows 1 (decode (g (anchor (p 0)))) p := by
  intro n hn
  have pos : 0 < n := Nat.pos_of_ne_zero (fun e => by subst n; contradiction)
  rw [hp _ hn]
  unfold project
  rw [show cut p n 0 = p 0 from ite_eq_left pos]

theorem local_replay {i r p : Real} {j : J} (w : Real)
    (hw : ok j w = true) (e : p 0 = decode i 0 zeros) (hp : Follows 1 (decode r) p) :
    out ok i r j (tag (weave w (first p))) = p := by
  unfold out revise
  rw [ite_eq_right (by exact Nat.one_ne_zero),untag,first_weave,second_weave,ite_eq_left hw]
  have he : keep (decode i 0 zeros) (first p) = first p := by
    funext n
    cases n with
    | zero => exact e.symm
    | succ => rfl
  rw [he]
  exact duel_eq (replay_left p) hp

theorem left (em : ∀ P : Prop, P ∨ ¬P) (gap : Gap ok) (i : Real) (h : Real → J → Real)
    (p : Real) (hp : Follows 0 (decode i) p) :
    ∃ r j, out ok i r j (h r j) = p := by
  let r := encode (script (second p))
  have bad : ∃ j, ok j (first (tail (h r j))) ≠ true := by
    apply (em _).resolve_right
    intro hn
    apply gap.2
    exact ⟨fun j => first (tail (h r j)),fun j =>
      (em _).resolve_right (fun e => hn ⟨j,e⟩)⟩
  obtain ⟨j,hj⟩ := bad
  refine ⟨r,j,?_⟩
  have he : revise ok i (h r j) j = decode i := by
    unfold revise
    rw [ite_eq_right hj,ite_self]
  unfold out
  rw [he]
  exact duel_eq hp (follows_encode (replay_right p))

theorem right (gap : Gap ok) (g : Real → Real) (k : Real → J)
    (p : Real) (hp : Follows 1 (project g) p) :
    ∃ i c, out ok i (g i) (k i) c = p := by
  obtain ⟨w,hw⟩ := gap.1 (k (anchor (p 0)))
  have e : p 0 = decode (anchor (p 0)) 0 zeros := by
    have he : cut zeros 0 = zeros := by funext; simp [cut,zeros]
    unfold anchor
    rw [← he,encode_spec]
    rfl
  exact ⟨_,_,local_replay ok w hw e (project_spec g hp)⟩

theorem lift_left (s : Strategy) (r : Real) (j : J) :
    Follows 0 s (out ok (encode s) r j zeros) :=
  recover (duel_left (decode (encode s)) (decode r))

theorem lift_right (t : Strategy) (i : Real) (j : J) (c : Real) :
    Follows 1 t (out ok i (encode t) j c) := recover (duel_right _ _)

end Challenge
end ResponseGames

namespace ResponseGames.Challenge

/-- A single statement of projection and lifting for arbitrary challenges. -/
def Complete {J : Type} (F : Real → Real → J → Real → Real) : Prop :=
  (∀ i (h : Real → J → Real) p, Follows 0 (decode i) p → ∃ r j, F i r j (h r j) = p) ∧
  (∀ g (k : Real → J) p, Follows 1 (project g) p → ∃ i c, F i (g i) (k i) c = p) ∧
  (∀ s r j, Follows 0 s (F (encode s) r j zeros)) ∧
  (∀ t i j c, Follows 1 t (F i (encode t) j c))

theorem complete {J : Type} (ok : J → Real → Bool) (em : ∀ P : Prop, P ∨ ¬P)
    (h : Gap ok) : Complete (out ok) :=
  ⟨left ok em h,right ok h,lift_left ok,lift_right ok⟩

theorem membership (dec : Tests) (ad : AD) :
    ∃ F : Real → Real → NonemptyFamilies → Real → Real, Complete F := by
  let ok := fun j w => @decide (memberOf j w) (dec _)
  have iff (j w) : ok j w = true ↔ memberOf j w := @decide_eq_true_iff _ _
  refine ⟨_,complete ok (em_of_ad ad) ⟨?_,?_⟩⟩
  · intro j
    obtain ⟨w,hw⟩ := member_total j
    exact ⟨w,(iff _ _).mpr hw⟩
  · rintro ⟨f,hf⟩
    exact member_no_selector ad ⟨fun j w => w = f j,
      ⟨fun _ => ⟨_,rfl⟩,fun _ _ _ a b => a.trans b.symm⟩,
      fun j w e => e.symm ▸ (iff _ _).mp (hf j)⟩

/-- Even with arbitrary move sets the two-move analogue cannot
uniformly lift the II scripts. -/
theorem no_two {I B : Type} (P : Protocol I B) (ad : AD) (proj : P.HasProjection)
    (L : Real → I → B → Prop) (h : ∀ y, P.LegalReply (L y) ∧
      ∀ i b, L y i b → second (P.out i b) = y) : False := by
  have hf (y : Real) : P.Focus zeros y (L y) :=
    ⟨(h y).1,fun i b hb n _ => congrFun ((h y).2 i b hb) n⟩
  exact P.no_separated_family ad proj (hf zeros) (fun w => hf (tag w))
    (n := 0) (fun _ => Nat.one_ne_zero) (fun _ _ e => congrArg tail e)

end ResponseGames.Challenge
