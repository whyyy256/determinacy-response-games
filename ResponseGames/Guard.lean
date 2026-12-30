import ResponseGames.Protocol

/-!
A converse to the obstruction theorem. A relation without a choice
function supplies a guard on optional moves. Passing is always legal.
-/
namespace ResponseGames

variable {I B : Type} (D : I → B → Prop) (total : ∀ i, ∃ b, D i b)

def guardLegal (i : Strategy × I) : Option (B × Real) → Prop
  | none => True
  | some (b,_) => D i.2 b

def guardOut (i : Strategy × I) : Option (B × Real) → Real
  | none => against i.1 zeros
  | some (_,y) => against i.1 y

include total in
theorem guardLift (i : Strategy × I) (y : Real) :
    ∃ b, guardLegal D i b ∧ guardOut i b = against i.1 y := by
  obtain ⟨b,hb⟩ := total i.2
  exact ⟨some (b,y),hb,rfl⟩

def guarded (D : I → B → Prop) (total : ∀ i, ∃ b, D i b) :
    Protocol (Strategy × I) (Option (B × Real)) where
  legal := guardLegal D
  out := guardOut
  row := Prod.fst
  liftPlay := guardLift D total

theorem forced_pass (em : ∀ P : Prop, P ∨ ¬P) (hD : ¬ CanSelect D)
    {g} (hg : (guarded D total).LegalReply g) (s : Strategy) :
    ∃ i, g (s,i) none := by
  apply (em _).resolve_right
  intro hn
  apply hD
  refine ⟨fun i b => ∃ y, g (s,i) (some (b,y)), ⟨?_,?_⟩,?_⟩
  · intro i
    obtain ⟨a,ha⟩ := hg.1.1 (s,i)
    cases a with
    | none => exact (hn ⟨i,ha⟩).elim
    | some z => exact ⟨z.1,z.2,ha⟩
  · rintro i b c ⟨y,hy⟩ ⟨z,hz⟩
    exact congrArg Prod.fst (Option.some.inj (hg.1.2 _ _ _ hy hz))
  · rintro i b ⟨y,hy⟩
    exact hg.2 _ _ hy

theorem constant_projection (em : ∀ P : Prop, P ∨ ¬P) (hD : ¬ CanSelect D) :
    (guarded D total).HasProjection := by
  refine ⟨fun g t => (guarded D total).LegalReply g ∧ t = script zeros, ?_⟩
  constructor
  · exact fun _ hg => ⟨_,hg,rfl⟩
  · rintro g _ ⟨hg,rfl⟩
    refine ⟨hg,fun p hp => ?_⟩
    let s := script (first p)
    have h : Follows 0 s p := by
      intro n hn
      unfold s script first
      rw [even_index hn]
    have e : second p = zeros := by
      funext n
      unfold second
      rw [hp _ (by simp)]
      rfl
    obtain ⟨i,hi⟩ := forced_pass D total em hD hg s
    refine ⟨(s,i),none,hi,?_⟩
    change against s zeros = p
    rw [← e, against_eq h]
  · exact fun _ _ _ ht hu => ht.2.trans hu.2.symm

theorem guarded_undetermined (em : ∀ P : Prop, P ∨ ¬P) (hD : ¬ CanSelect D) :
    ¬ (guarded D total).Determines (fun p => p 1 = 0) := by
  rintro (⟨i,h⟩|⟨g,hg,h⟩)
  · obtain ⟨b,hb⟩ := total i.2
    have z : against i.1 (tag zeros) 1 = 0 := h (some (b,tag zeros)) hb
    have o : against i.1 (tag zeros) 1 = 1 := congrFun (against_II i.1 (tag zeros)) 0
    exact Nat.zero_ne_one (z.symm.trans o)
  · obtain ⟨i,hi⟩ := forced_pass D total em hD hg (script zeros)
    exact h _ _ hi (congrFun (against_II (script zeros) zeros) 0)

abbrev NonemptyFamilies := {S : Family // InhabitedSet S}
def memberOf (S : NonemptyFamilies) (w : Real) : Prop := S.val w
theorem member_total (S : NonemptyFamilies) : ∃ w, memberOf S w := S.property

theorem member_no_selector (ad : AD) : ¬ CanSelect memberOf := by
  rintro ⟨g,hg,hm⟩
  apply ad_no_choice ad
  refine ⟨fun S w => ∃ h : InhabitedSet S, g ⟨S,h⟩ w, ?_⟩
  constructor
  · intro S hs
    obtain ⟨w,hw⟩ := hg.1 ⟨S,hs⟩
    exact ⟨w,hs,hw⟩
  · rintro S w ⟨hs,h⟩
    exact hm ⟨S,hs⟩ w h
  · rintro S u v ⟨hs,h⟩ ⟨_,h'⟩
    exact hg.2 ⟨S,hs⟩ _ _ h h'

theorem repair (ad : AD) :
    (guarded memberOf member_total).HasProjection ∧
    ¬ (guarded memberOf member_total).Determines (fun p => p 1 = 0) :=
  ⟨constant_projection _ _ (em_of_ad ad) (member_no_selector ad),
   guarded_undetermined _ _ (em_of_ad ad) (member_no_selector ad)⟩

end ResponseGames
