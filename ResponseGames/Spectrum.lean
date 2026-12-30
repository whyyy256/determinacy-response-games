import ResponseGames.Separation

/-!
A two-move protocol cannot retain uncountably many prescribed outputs,
even at a single ordinary input. The index set for legal replies can
be much larger than the reals. Only the move pairs need real codes.
-/
namespace ResponseGames.Protocol

variable {I B : Type} (P : Protocol I B)

/-- Along every play whose I stream agrees with x through n,
the n-th II output is fixed to y n. -/
def Focus (x y : Real) (g : I → B → Prop) : Prop :=
  P.LegalReply g ∧ ∀ i b, g i b → ∀ n, Through (first (P.out i b)) x n →
    second (P.out i b) n = y n

def Spectrum (x : Real) : Family := fun y => ∃ g, P.Focus x y g

theorem focus_at {x y : Real} {g} (h : P.Focus x y g) {i b} (hb : g i b)
    (he : first (P.out i b) = x) : second (P.out i b) = y := by
  funext n
  exact h.2 _ _ hb n (fun j _ => congrFun he j)

/-- A baseline reply samples an I stream. If its tail lies in S
then switch to the rule indexed by that tail. -/
def mix (base : I → B → Prop) (alt : Real → I → B → Prop) (n : Nat) (S : Family)
    (i : I) (b : B) : Prop :=
  ∃ b₀, base i b₀ ∧
    let w := after n (first (P.out i b₀))
    (S w ∧ alt w i b) ∨ (¬ S w ∧ b = b₀)

variable {base : I → B → Prop} {alt : Real → I → B → Prop}
  {n : Nat} {S : Family} {x y₀ : Real} {y : Real → Real}

theorem mix_legal (ad : AD) (hb : P.LegalReply base) (ha : ∀ w, P.LegalReply (alt w)) :
    P.LegalReply (P.mix base alt n S) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    obtain ⟨b,h⟩ := hb.1.1 i
    let w := after n (first (P.out i b))
    rcases em_of_ad ad (S w) with hw|hw
    · obtain ⟨c,hc⟩ := (ha w).1.1 i
      exact ⟨c,b,h,.inl ⟨hw,hc⟩⟩
    · exact ⟨b,b,h,.inr ⟨hw,rfl⟩⟩
  · rintro i b c ⟨v,hv,hb'⟩ ⟨v',hv',hc'⟩
    have e := hb.1.2 i _ _ hv hv'
    subst v'
    rcases hb' with ⟨h,k⟩|⟨h,k⟩ <;> rcases hc' with ⟨h',k'⟩|⟨h',k'⟩
    · exact (ha _).1.2 _ _ _ k k'
    · exact (h' h).elim
    · exact (h h').elim
    · exact k.trans k'.symm
  · rintro i b ⟨v,hv,⟨_,h⟩|⟨_,rfl⟩⟩
    · exact (ha _).2 _ _ h
    · exact hb.2 _ _ hv

theorem mix_read (hb : P.Focus x y₀ base) (ha : ∀ w, P.Focus x (y w) (alt w))
    (sep : ∀ w, y w n ≠ y₀ n) (hs : InhabitedSet S) {t}
    (ht : P.Refines (P.mix base alt n S) t) {p} (hp : Follows 1 t p)
    (hex : first p = x) : ∃ w, S w ∧ second p = y w := by
  obtain ⟨w,hw⟩ := hs
  obtain ⟨q,hq,hx⟩ := play_II t (splice n x w)
  have hthrough : Through (first q) x n := by rw [hx]; exact through_splice _ _ _
  have he : second q n = second p n := causal_II hq hp (by rwa [hex])
  have hn : second q n ≠ y₀ n := by
    obtain ⟨i,b,⟨v,hv,h⟩,e⟩ := ht q hq
    rcases h with ⟨_,hc⟩|⟨hnot,rfl⟩
    · rw [← e] at hthrough ⊢
      rw [(ha _).2 _ _ hc n hthrough]
      exact sep _
    · rw [e,hx,after_splice] at hnot
      exact (hnot hw).elim
  obtain ⟨i,b,⟨v,hv,h⟩,e⟩ := ht p hp
  rw [← e] at hex he ⊢
  rcases h with ⟨hm,hc⟩|⟨_,rfl⟩
  · exact ⟨_,hm,P.focus_at (ha _) hc hex⟩
  · exact (hn (he.trans (congrFun (P.focus_at hb hv hex) n))).elim

theorem no_separated_family (ad : AD) (proj : P.HasProjection)
    (hb : P.Focus x y₀ base) (ha : ∀ w, P.Focus x (y w) (alt w))
    (sep : ∀ w, y w n ≠ y₀ n) (inj : ∀ u v, y u = y v → u = v) : False := by
  obtain ⟨G,hG⟩ := proj
  let C := fun S w => S w ∧ ∃ t p, G (P.mix base alt n S) t ∧ Follows 1 t p ∧
    first p = x ∧ second p = y w
  apply ad_no_choice ad
  refine ⟨C,?_⟩
  constructor
  · intro S hs
    have leg : P.LegalReply (P.mix base alt n S) := P.mix_legal ad hb.1 (fun w => (ha w).1)
    obtain ⟨t,ht⟩ := hG.total _ leg
    obtain ⟨p,hp,hex⟩ := play_II t x
    obtain ⟨w,hw,e⟩ := P.mix_read hb ha sep hs (hG.valid _ _ ht).2 hp hex
    exact ⟨w,hw,t,p,ht,hp,hex,e⟩
  · exact fun _ _ h => h.1
  · rintro S a b ⟨_,t,p,ht,hp,ep,ap⟩ ⟨_,t',q,ht',hq,eq,bq⟩
    have e := hG.unique _ _ _ ht ht'
    subst t'
    exact inj _ _ (ap.symm.trans ((second_unique hp hq (ep.trans eq.symm)).trans bq))

theorem spectrum_small (ad : AD) (proj : P.HasProjection) (code : I → B → Real)
    (inj : ∀ i b i' b', code i b = code i' b' → i = i' ∧ b = b') (x : Real) :
    Small (P.Spectrum x) := by
  let read := fun (A : Family) i b => A (code i b)
  let H := fun y A => P.Focus x y (read A)
  have cover (y) (h : P.Spectrum x y) : ∃ A, H y A := by
    obtain ⟨g,hg⟩ := h
    let A := fun r => ∃ i b, g i b ∧ code i b = r
    have eq : read A = g := by
      funext i b
      apply propext
      constructor
      · rintro ⟨j,c,hc,e⟩
        obtain ⟨rfl,rfl⟩ := inj _ _ _ _ e
        exact hc
      · exact fun he => ⟨i,b,he,rfl⟩
    exact ⟨A,by unfold H; rwa [eq]⟩
  apply (em_of_ad ad _).resolve_right
  intro hl
  obtain ⟨f⟩ := forked_exists ad H (fun hs => hl (hs.sub cover))
  exact P.no_separated_family (alt := fun w => read (f.data w)) (y := f.val)
    ad proj f.root_ok f.data_ok f.separate f.unique

end ResponseGames.Protocol
