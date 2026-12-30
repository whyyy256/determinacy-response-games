import ResponseGames.Online
import ResponseGames.Classification

/-!
Realization of every prescribed nonempty countable output spectrum
when real uniformization fails. The rules below choose freely from
a countable library. Arbitrary other plays are available locally by
supplying a valid witness, but witnesses cannot be chosen globally.
-/
namespace ResponseGames.Realization
open Dispatch

variable {ok : Real → Real → Bool} (h : Tree.Missing ok) (lib : Nat → Real)

def respond (ok : Real → Real → Bool) (lib : Nat → Real) (i b : Real) : Real :=
  if b 0 = 0 ∧ ok (second i) (first (tail b)) = true
  then second (tail b) else lib (b 0 - 1)

def request (n : Nat) : Real := fun _ => n+1

theorem request_eq (i : Real) (n : Nat) :
    respond ok lib i (request n) = lib n := by
  simp [respond,request]

def make (h : Tree.Missing ok) (lib : Nat → Real) : Protocol Real Real where
  legal _ _ := True
  row i := decode (first i)
  out i b := against (decode (first i)) (respond ok lib i b)
  liftPlay i y := by
    obtain ⟨w,hw⟩ := h.1 (second i)
    let b : Real := fun n => if n = 0 then 0 else weave w y (n-1)
    have e : tail b = weave w y := by funext; simp [tail,b]
    exact ⟨b,trivial,by simp only [respond,e,first_weave,second_weave,
      ite_eq_left (show b 0 = 0 ∧ ok (second i) w = true from ⟨rfl,hw⟩)]⟩

def outputs (P : Protocol Real Real) (lib : Nat → Real) (g : Real → Real → Prop) :
    Payoff := fun x y => InList lib y ∧ ∃ i b, g i b ∧ P.out i b = weave x y

theorem fallback (dec : Tests) {g} (hg : (make h lib).LegalReply g) (s : Strategy) :
    ∃ p, Follows 0 s p ∧ outputs (make h lib) lib g (first p) (second p) := by
  let i := fun j => weave (encode s) j
  let b := fun j => graphRead dec g (i j)
  have ex : ∃ j, ok j (first (tail (b j))) ≠ true := by
    apply (dec.em _).resolve_right
    intro hn
    exact h.2 ⟨fun j => first (tail (b j)),fun j =>
      (dec.em _).resolve_right (fun hn' => hn ⟨j,hn'⟩)⟩
  obtain ⟨j,hj⟩ := ex
  let p := (make h lib).out (i j) (b j)
  have ep : p = against (decode (encode s)) (lib (b j 0 - 1)) := by
    change against (decode (first (i j))) (respond ok lib (i j) (b j)) = _
    unfold i respond
    rw [first_weave,second_weave,ite_eq_right (fun e => hj e.2)]
  refine ⟨p,?_,⟨b j 0 - 1,by rw [ep,against_II]⟩,i j,b j,graphRead_mem dec hg.1 _,?_⟩
  · rw [ep]
    intro n hn
    exact (against_I _ _ n hn).trans (encode_spec _ _ _)
  · exact ext_play (first_weave _ _).symm (second_weave _ _).symm

theorem listed (dec : Tests) (ad : AD) {g} (hg : (make h lib).LegalReply g) :
    Listed lib (outputs (make h lib) lib g) := by
  obtain ⟨f,hf⟩ := online_of_meets ad (fallback h lib dec hg)
  exact ⟨f,hf,fun x => (hf.2 x).1⟩

theorem projection (dec : Tests) (ad : AD) : (make h lib).HasProjection := by
  obtain ⟨F,hF⟩ := selected dec lib
  let P := make h lib
  refine ⟨fun g t => P.LegalReply g ∧ t = F (outputs P lib g),?_⟩
  constructor
  · exact fun _ hg => ⟨_,hg,rfl⟩
  · rintro g _ ⟨hg,rfl⟩
    refine ⟨hg,fun p hp => ?_⟩
    obtain ⟨i,b,hb,e⟩ := (hF _ (listed h lib dec ad hg) p hp).2
    exact ⟨i,b,hb,e.trans (ext_play (first_weave _ _) (second_weave _ _))⟩
  · exact fun _ _ _ a b => a.2.trans b.2.symm

theorem accepts (ad : AD) {y} (hy : InList lib y) :
    (make h lib).Determines (avoidScript y) := by
  obtain ⟨n,rfl⟩ := hy
  apply ((make h lib).forces_script ad _).mpr
  refine ⟨fun _ b => b = request n,⟨⟨fun _ => ⟨_,rfl⟩,
    fun _ _ _ l r => l.trans r.symm⟩,fun _ _ _ => trivial⟩,?_⟩
  rintro i _ rfl
  change second (against _ (respond ok lib i (request n))) = _
  rw [request_eq,against_II]

theorem only_listed (dec : Tests) (ad : AD) {x y}
    (hy : (make h lib).Spectrum x y) : InList lib y := by
  obtain ⟨g,hg⟩ := hy
  obtain ⟨f,hf,_⟩ := listed h lib dec ad hg.1
  obtain ⟨l,i,b,hb,e⟩ := hf.2 x
  have hx : first ((make h lib).out i b) = x := by rw [e,first_weave]
  have he := (make h lib).focus_at hg hb hx
  rw [e,second_weave] at he
  rwa [← he]

/-- Sharpness simultaneously for all inputs, and for the script tests. -/
theorem exact_spectrum (dec : Tests) (ad : AD) (hu : ¬ UniformReal) (lib : Nat → Real) :
    ∃ P : Protocol Real Real, P.HasProjection ∧ (∀ i b, P.legal i b) ∧
      (∀ x y, P.Spectrum x y ↔ InList lib y) ∧
      (∀ y, P.Determines (avoidScript y) ↔ InList lib y) := by
  obtain ⟨ok,h⟩ := Tree.missing_of_failure dec hu
  let P := make h lib
  refine ⟨P,projection h lib dec ad,fun _ _ => trivial,fun x y =>
    ⟨only_listed h lib dec ad, fun l => P.script_in_spectrum ad x (accepts h lib ad l)⟩,
    fun y => ⟨fun e => only_listed h lib dec ad (P.script_in_spectrum ad zeros e),
      accepts h lib ad⟩⟩

end ResponseGames.Realization

namespace ResponseGames.Realization
open Dispatch

variable {ok : Real → Real → Bool} (h : Tree.Missing ok) (lib : Nat → Real)

theorem forced_I (A : Family) :
    (∃ i, ∀ b, (make h lib).legal i b → A ((make h lib).out i b)) ↔
      ∃ s, ∀ p, Follows 0 s p → A p := by
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨(make h lib).row i,fun p hp => ?_⟩
    obtain ⟨b,hb,e⟩ := (make h lib).liftPlay i (second p)
    rw [against_eq hp] at e
    exact e ▸ hi b hb
  · rintro ⟨s,hs⟩
    refine ⟨weave (encode s) zeros,fun b _ => hs _ ?_⟩
    change Follows 0 s (against (decode (first (weave (encode s) zeros))) _)
    rw [first_weave]
    intro n hn
    exact (against_I _ _ _ hn).trans (encode_spec s n _)

theorem forced_II (dec : Tests) (ad : AD) (A : Family) :
    (∃ g, (make h lib).LegalReply g ∧ ∀ i b, g i b → A ((make h lib).out i b)) ↔
      Listed lib (fun x y => A (weave x y)) := by
  constructor
  · rintro ⟨g,hg,ha⟩
    obtain ⟨f,hf,hl⟩ := listed h lib dec ad hg
    refine ⟨f,⟨hf.1,fun x => ?_⟩,hl⟩
    obtain ⟨_,i,b,hb,e⟩ := hf.2 x
    exact e ▸ ha _ _ hb
  · rintro ⟨f,hf,hl⟩
    let P := make h lib
    let good := fun i n => A (P.out i (request n))
    have ex (i) : ∃ n, good i n := by
      obtain ⟨p,hp,ht⟩ := Protocol.play_both (P.row i) (asStrategy f)
      have eq := strategy_output hf.1 ht
      obtain ⟨n,hn⟩ := hl (first p)
      have lab : P.out i (request n) = p := by
        change against (P.row i) (respond ok lib i (request n)) = p
        rw [request_eq,← hn,← eq,against_eq hp]
      have e : weave (first p) (f (first p)) = p :=
        ext_play (first_weave _ _) ((second_weave _ _).trans eq.symm)
      refine ⟨n,?_⟩
      unfold good
      rw [lab,← e]
      exact hf.2 _
    let g := fun i => request (Least.pick dec (good i))
    refine ⟨fun i b => b = g i,⟨⟨fun _ => ⟨_,rfl⟩,
      fun _ _ _ l r => l.trans r.symm⟩,fun _ _ _ => trivial⟩,?_⟩
    rintro i _ rfl
    exact (Least.spec dec (ex i)).1

end ResponseGames.Realization
