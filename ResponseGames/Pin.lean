import ResponseGames.Cover

namespace ResponseGames.Cover
open Tree

variable (dec : Tests) (R : Relation) (ok : Real → Real → Bool)

def special (i c : Real) : Real :=
  if c 0 = 0 then against (decode i) zeros
  else @ite Real (Matches R (tail c) (predict (decode i))) (dec _)
    (weave (tail c) zeros) (against (decode i) zeros)

def out (i b c : Real) : Real :=
  if b 0 = 0 then special dec R i c else triple ok i (tail b) c

def part (i : Real) : Tree := node fun b => node fun c => leaf (out dec R ok i b c)

theorem normal (i b c : Real) : out dec R ok i (tag b) c = triple ok i b c := by
  unfold out
  rw [ite_eq_right (by exact Nat.one_ne_zero),untag]

theorem spec (refl : ∀ x, R x x) (i c : Real) :
    second (special dec R i c) = zeros ∧
      Matches R (first (special dec R i c)) (predict (decode i)) := by
  have h : second (against (decode i) zeros) = zeros ∧
      Matches R (first (against (decode i) zeros)) (predict (decode i)) :=
    ⟨against_II _ _,rfl,refl _⟩
  unfold special
  split
  · exact h
  · split
    · rw [first_weave,second_weave]
      exact ⟨rfl,by assumption⟩
    · exact h

theorem prefixes (refl : ∀ x, R x x) : Prefixes (out dec R ok) := by
  have head (i b c) : out dec R ok i b c 0 = decode i 0 zeros := by
    unfold out
    split
    · have e := opening (against_I (decode i) zeros)
      exact (spec dec R refl i c).2.1.symm.trans e
    · exact Challenge.head ok _ _ _ _
  refine ⟨fun i b c d e => (head i b c).trans (head i d e).symm,?_⟩
  intro i b c e
  unfold out
  split
  · exact congrFun ((spec dec R refl i c).1.trans (spec dec R refl i e).1.symm) 0
  · exact (triple_prefixes ok).2 _ _ _ _

theorem fixed (em : ∀ P : Prop, P ∨ ¬P) (gap : Missing ok) :
    Committed (part dec R ok) decode := by
  intro i s P hP p hp
  apply committed ok em gap i (fun xs => s (xs.map tag)) P _ p hp
  intro b
  have he : P (out dec R ok i (tag b) (s [tag b])) := hP (tag b)
  rwa [normal] at he

theorem lifted : (node (part dec R ok)).LiftsBoth := by
  refine ⟨fun a s => match a with
    | true => fun _ => tag (weave (encode s) zeros)
    | false => backward false s,?_⟩
  intro a s
  cases a with
  | false =>
    intro b
    change Follows 0 s (out dec R ok (encode s) b zeros)
    unfold out
    split
    · unfold special
      rw [ite_eq_left (show zeros 0 = 0 from rfl)]
      exact recover (against_I _ _)
    · exact Challenge.lift_left ok _ _ _
  | true =>
    intro i c
    change Follows 1 s (out dec R ok i (tag (weave (encode s) zeros)) c)
    rw [normal]
    unfold triple
    rw [first_weave]
    exact Challenge.lift_right ok _ _ _ _

theorem won (refl : ∀ x, R x x) : DecidesWith (part dec R ok) (test R decode) := by
  right
  refine ⟨fun _ _ => zeros,fun i c h => ?_⟩
  apply h
  change pin R (predict (decode i)) (out dec R ok i zeros c)
  unfold out
  rw [ite_eq_left (show zeros 0 = 0 from rfl)]
  exact ⟨congrFun (spec dec R refl i c).1 0,(spec dec R refl i c).2⟩

def name (v : Real) := encode (script v)
theorem predicted (v : Real) : predict (decode (name v)) = v := by
  have hf := recover (against_I (decode (encode (script v))) zeros)
  funext n
  unfold predict name first
  rw [hf _ (by simp)]
  unfold script
  rw [Nat.mul_div_cancel_left _ (by decide)]

theorem digit (v : Real) : decode (name v) 0 zeros = v 0 :=
  (opening (against_I _ zeros)).symm.trans (congrFun (predicted v) 0)

variable (l : Nat → Real) (b : Real → Real)

def active (a n : Nat) : Prop := l n 0 = a ∧ b (name (l n)) 0 ≠ 0
noncomputable def atDigit (a : Nat) : Strategy :=
  @ite Strategy (∃ n, active l b a n) (dec _)
    (decode (first (tail (b (name (l (Least.pick dec (active l b a))))))))
    (script zeros)

noncomputable def projectII : Strategy := fun n z => atDigit dec l b (z 0) n z

theorem projectII_spec {p} (hp : Follows 1 (projectII dec l b) p) :
    Follows 1 (atDigit dec l b (p 0)) p := by
  intro n hn
  have pos : 0 < n := Nat.pos_of_ne_zero (fun e => by subst n; contradiction)
  rw [hp _ hn]
  unfold projectII
  rw [show cut p n 0 = p 0 from ite_eq_left pos]

theorem transfer (gap : Missing ok) (cover : ∀ x, ∃ n, Matches R x (l n))
    {p} (hp : Follows 1 (projectII dec l b) p) : ∃ i c, out dec R ok i (b i) c = p := by
  have ht := projectII_spec dec l b hp
  unfold atDigit at ht
  rcases dec.em (∃ n, active l b (p 0) n) with h|h
  · rw [ite_eq_left h] at ht
    let n := Least.pick dec (active l b (p 0))
    have e : active l b (p 0) n := (Least.spec dec h).1
    let i := name (l n)
    obtain ⟨w,hw⟩ := gap.1 (second (tail (b i)))
    refine ⟨i,tag (weave w (first p)),?_⟩
    unfold out
    rw [ite_eq_right e.2]
    exact Challenge.local_replay ok w hw (e.1.symm.trans (digit (l n)).symm) ht
  · rw [ite_eq_right h] at ht
    obtain ⟨n,hn⟩ := cover (first p)
    have he : b (name (l n)) 0 = 0 := (dec.em _).resolve_right
      (fun e => h ⟨n,hn.1,e⟩)
    refine ⟨name (l n),tag (first p),?_⟩
    unfold out special
    rw [ite_eq_left he,ite_eq_right (by exact Nat.one_ne_zero),untag,predicted,ite_eq_left hn]
    exact ext_play (first_weave _ _) ((second_weave _ _).trans (script_eq ht).symm)

theorem projection (gap : Missing ok) (cover : ∀ x, ∃ n, Matches R x (l n)) :
    (node (part dec R ok)).ProjectsBoth := by
  refine ⟨fun a s => match a with | true => projectII dec l (fun i => s [i]) | false => decode (s []),?_⟩
  intro a s P hP p hp
  cases a with
  | false => exact fixed dec R ok dec.em gap _ _ _ hP _ hp
  | true =>
    obtain ⟨i,c,e⟩ := transfer dec R ok l (fun i => s [i]) gap cover hp
    exact e ▸ hP i c

end ResponseGames.Cover
