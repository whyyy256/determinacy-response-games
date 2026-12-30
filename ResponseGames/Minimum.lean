import ResponseGames.Three

namespace ResponseGames.Tree

theorem to_protocol (dec : Tests) (out : Real → Real → Real) (proj : (two out).ProjectsBoth) :
    ∃ P : Protocol Real Real, P.HasProjection ∧ ∀ A, (two out).Decides A → P.Determines A := by
  obtain ⟨φ,hφ⟩ := proj
  let row := fun i => φ false (fun _ => i)
  have lift (i y) : ∃ b, True ∧ out i b = against (row i) y :=
    hφ false (fun _ => i) (fun p => ∃ b, True ∧ out i b = p)
      (fun b => ⟨b,trivial,rfl⟩) _ (against_I (row i) y)
  let P : Protocol Real Real := ⟨fun _ _ => True,out,row,lift⟩
  let policy := fun (g : Real → Real → Prop) (xs : List Real) =>
    Dispatch.graphRead dec g (xs.headD zeros)
  refine ⟨P,⟨fun g t => P.LegalReply g ∧ t = φ true (policy g),?_⟩,?_⟩
  · constructor
    · exact fun _ hg => ⟨_,hg,rfl⟩
    · rintro g _ ⟨hg,rfl⟩
      refine ⟨hg,?_⟩
      exact hφ true (policy g) (fun p => ∃ i b, g i b ∧ out i b = p)
        (fun i => ⟨i,_,Dispatch.graphRead_mem dec hg.1 i,rfl⟩)
    · exact fun _ _ _ h k => h.2.trans k.2.symm
  · rintro A (⟨s,hs⟩|⟨t,ht⟩)
    · exact .inl ⟨s [],fun b _ => hs b⟩
    · refine .inr ⟨fun i b => b = t [i],⟨⟨fun _ => ⟨_,rfl⟩,
        fun _ _ _ e e' => e.trans e'.symm⟩,fun _ _ _ => trivial⟩,?_⟩
      rintro i _ rfl
      exact ht i

theorem two_losses (dec : Tests) (ad : AD) (out : Real → Real → Real)
    (proj : (two out).ProjectsBoth) :
    ∃ f : Real → Real, (∀ x y, f x = f y → x = y) ∧
      (∀ x, Determined (avoidScript (f x)) ∧ ¬ (two out).Decides (avoidScript (f x))) ∧
      (∀ x n, f x (2*n+1) = x n) := by
  obtain ⟨P,hP,tr⟩ := to_protocol dec out proj
  obtain ⟨f,hf,h,h'⟩ := P.many_failures ad hP
  exact ⟨f,hf,fun x => ⟨(h x).1,fun e => (h x).2 (tr _ e)⟩,h'⟩

theorem two_impossible (dec : Tests) (ad : AD) (out : Real → Real → Real)
    (proj : (two out).ProjectsBoth) : ¬ ∀ A, (two out).Decides A := by
  obtain ⟨_,_,h,_⟩ := two_losses dec ad out proj
  exact fun h' => (h zeros).2 (h' _)

/-- Exact minimum among fixed-length real protocols. Simultaneous lifting
is achieved at length three. Even pointwise determinacy fails at length two. -/
theorem minimum (dec : Tests) (ad : AD) :
    (∀ out, (two out).ProjectsBoth → ¬ ∀ A, (two out).Decides A) ∧
    ((∃ out, Prefixes out ∧ (three out).ProjectsBoth ∧ (three out).LiftsBoth ∧
      ∀ A, (three out).Decides A) ↔ ¬ UniformReal) ∧
    ((∃ T : Tree, T.ProjectsBoth ∧ ∀ A, T.Decides A) ↔ ¬ UniformReal) := by
  have enough : ¬ UniformReal → ∃ out, Prefixes out ∧ (three out).ProjectsBoth ∧
      (three out).LiftsBoth ∧ ∀ A, (three out).Decides A := by
    intro hu
    obtain ⟨ok,h⟩ := missing_of_failure dec hu
    have pr := triple_projection ok (em_of_ad ad) h
    exact ⟨_,triple_prefixes ok,pr,triple_lift ok,
      fun A => (decides_iff pr (triple_lift ok) A).mpr (ad A)⟩
  refine ⟨two_impossible dec ad,⟨?_,enough⟩,⟨?_,?_⟩⟩
  · rintro ⟨_,_,hp,_⟩ u
    exact no_projection ad u _ hp
  · rintro ⟨_,hp,_⟩ u
    exact no_projection ad u _ hp
  · intro hu
    obtain ⟨_,_,hp,_,hd⟩ := enough hu
    exact ⟨_,hp,hd⟩

end ResponseGames.Tree
