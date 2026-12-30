import ResponseGames.Neighborhood

namespace ResponseGames.Neighborhood
open Tree

variable (dec : Tests) (U : System) (ok : Real → Real → Bool)

def label (i b c : Real) := Cover.out dec (U (b 1)) ok i b c
def subtree (i : Real) := node fun b => node fun c => leaf (label dec U ok i b c)

theorem prefixes (basic : Basic U) : Prefixes (label dec U ok) := by
  refine ⟨?_,fun i b c e => (Cover.prefixes dec _ ok (basic.1 (b 1))).2 i b c e⟩
  have h (i b c) : label dec U ok i b c 0 = triple ok i zeros zeros 0 := by
    unfold label
    rw [(Cover.prefixes dec _ ok (basic.1 (b 1))).1 i b c (tag zeros) zeros,Cover.normal]
  exact fun i b c d e => (h i b c).trans (h i d e).symm

theorem fixed (gap : Missing ok) : Committed (subtree dec U ok) decode := by
  intro i s P hP p hp
  apply committed ok dec.em gap i (fun xs => s (xs.map tag)) P _ p hp
  intro b
  have he : P (label dec U ok i (tag b) (s [tag b])) := hP (tag b)
  unfold label at he
  rwa [Cover.normal] at he

theorem lifted : (node (subtree dec U ok)).LiftsBoth := by
  refine ⟨fun a s => match a with
    | true => fun _ => tag (weave (encode s) zeros)
    | false => backward false s,?_⟩
  intro a s
  cases a with
  | false =>
    intro b
    change Follows 0 s (label dec U ok (encode s) b zeros)
    unfold label Cover.out
    split
    · unfold Cover.special
      rw [ite_eq_left (show zeros 0 = 0 from rfl)]
      exact recover (against_I _ _)
    · exact Challenge.lift_left ok _ _ _
  | true =>
    intro i c
    change Follows 1 s (label dec U ok i (tag (weave (encode s) zeros)) c)
    unfold label
    rw [Cover.normal]
    unfold triple
    rw [first_weave]
    exact Challenge.lift_right ok _ _ _ _

def request (n : Nat) : Real
  | 0 => 0
  | _+1 => n

theorem pins (basic : Basic U) : UniformPins U (subtree dec U ok) decode := by
  refine ⟨fun n _ _ => request n,?_⟩
  intro n i c
  change Cover.pin (U n) (Cover.predict (decode i)) (label dec U ok i (request n) c)
  unfold label Cover.out
  rw [ite_eq_left (show request n 0 = 0 from rfl)]
  have h := Cover.spec dec _ (basic.1 n) i c
  exact ⟨congrFun h.1 0,h.2⟩

variable (choose : Family → Real) (b : Real → Real)

def reply (a : Nat) : Strategy :=
  let C := Residual U b a
  @ite Strategy (InhabitedSet C) (dec _)
    (decode (first (tail (b (Cover.name (choose C)))))) (script zeros)

def online : Strategy := fun n z => reply dec U choose b (z 0) n z

theorem transfer (gap : Missing ok) (basic : Basic U)
    (sel : ∀ C, Closed U C → InhabitedSet C → C (choose C)) {p}
    (hp : Follows 1 (online dec U choose b) p) :
    ∃ i c, label dec U ok i (b i) c = p := by
  have ht : Follows 1 (reply dec U choose b (p 0)) p := by
    intro n hn
    have pos : 0 < n := Nat.pos_of_ne_zero (fun e => by subst n; contradiction)
    rw [hp _ hn]
    unfold online
    rw [show cut p n 0 = p 0 from ite_eq_left pos]
  let C := Residual U b (p 0)
  unfold reply at ht
  dsimp only at ht
  rcases dec.em (InhabitedSet C) with h|h
  · rw [ite_eq_left h] at ht
    let v := choose C
    have hv : C v := sel _ (closed U b basic dec.em _) h
    have he : b (Cover.name v) 0 ≠ 0 := fun e =>
      hv.2 ⟨v,e,rfl,basic.1 _ _⟩
    let i := Cover.name v
    obtain ⟨w,hw⟩ := gap.1 (second (tail (b i)))
    refine ⟨i,tag (weave w (first p)),?_⟩
    unfold label Cover.out
    rw [ite_eq_right he]
    exact Challenge.local_replay ok w hw (hv.1.symm.trans (Cover.digit v).symm) ht
  · rw [ite_eq_right h] at ht
    have ex : ∃ v, b (Cover.name v) 0 = 0 ∧
        Cover.Matches (U (b (Cover.name v) 1)) (first p) v :=
      (dec.em _).resolve_right (fun e => h ⟨first p,rfl,e⟩)
    obtain ⟨v,he,hm⟩ := ex
    refine ⟨Cover.name v,tag (first p),?_⟩
    unfold label Cover.out Cover.special
    rw [ite_eq_left he,ite_eq_right (by exact Nat.one_ne_zero),untag,
      Cover.predicted,ite_eq_left hm]
    exact ext_play (first_weave _ _) ((second_weave _ _).trans (script_eq ht).symm)

theorem projection (gap : Missing ok) (basic : Basic U) (loeb : Loeb U) :
    (node (subtree dec U ok)).ProjectsBoth := by
  obtain ⟨g,hg⟩ := loeb
  refine ⟨fun a s => match a with
    | true => online dec U g (fun i => s [i])
    | false => decode (s []),?_⟩
  intro a s P hP p hp
  cases a with
  | false => exact fixed dec U ok gap _ _ _ hP _ hp
  | true =>
    obtain ⟨i,c,e⟩ := transfer dec U ok g (fun i => s [i]) gap basic hg hp
    exact e ▸ hP i c

include dec in
theorem classification (ad : AD) (basic : Basic U) :
    Possible U ↔ ¬ UniformReal ∧ Loeb U := by
  constructor
  · rintro ⟨f,row,pr,lift,_,win⟩
    exact ⟨fun u => no_projection ad u _ pr,necessary dec pr (tagged_of_lift lift) win⟩
  · rintro ⟨hu,h⟩
    obtain ⟨D,gap⟩ := missing_of_failure dec hu
    exact ⟨_,_,projection dec U D gap basic h,lifted dec U D,fixed dec U D gap,pins dec U D basic⟩

end ResponseGames.Neighborhood
