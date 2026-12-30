import ResponseGames.Support

/-! The local compatibility calculation in the model argument.
The forcing theorem, existence of the preserved extension, and
interpretation of names are external to this module. -/
namespace ResponseGames.Tickets

abbrev Conditions (K : Type) := Nat → K → K → Option Bool

variable {K : Type} [DecidableEq K]

/-- Number the finite strings by naturals. Only two columns of
one string are exchanged. -/
def exchange (p : Conditions K) (s : Nat) (j k : K) : Conditions K :=
  fun t u a => if t = s then
    if u = j then p t k a else if u = k then p t j a else p t u a
    else p t u a

def Compatible (p q : Conditions K) :=
  ∀ t u a b c, p t u a = some b → q t u a = some c → b = c

theorem fresh_swap {p : Conditions K} {s j k} (fresh : ∀ a, p s k a = none) :
    Compatible p (exchange p s j k) := by
  intro t u a b c hb hc
  unfold exchange at hc
  by_cases ht : t = s
  · subst t
    rw [ite_eq_left rfl] at hc
    by_cases hj : u = j
    · rw [ite_eq_left hj,fresh] at hc
      contradiction
    · rw [ite_eq_right hj] at hc
      by_cases hk : u = k
      · rw [hk,fresh] at hb
        contradiction
      · rw [ite_eq_right hk] at hc
        exact Option.some.inj (hb.symm.trans hc)
  · rw [ite_eq_right ht] at hc
    exact Option.some.inj (hb.symm.trans hc)

/-- A unique decision cannot be invariant under the swap that
sends the decided column to a fresh one. The predicate may
include any other requirements on conditions. -/
theorem collision (D : Conditions K → K → Prop)
    (unique : ∀ p q j k, Compatible p q → D p j → D q k → j = k)
    {p : Conditions K} {s : Nat} {j k : K} (ne : j ≠ k)
    (fresh : ∀ a, p s k a = none) (h : D p j)
    (move : D p j → D (exchange p s j k) k) : False :=
  ne (unique _ _ _ _ (fresh_swap fresh) h (move h))

/-- An abstract support theorem. For every purported output branch,
at each prefix there is a column decision. Away from finitely many
supporting branches the decision would move under a fresh swap. -/
def Decisions {E : Type} (π : E → Real) (J : Type) [DecidableEq J] :=
  ∀ g : Real → E → Prop, Functional g → ∃ l : List Real,
    ∀ y, image π g y → ∀ n,
      ∃ (D : Conditions J → J → Prop) (p : Conditions J) (j k : J),
        (∀ p q a b, Compatible p q → D p a → D q b → a = b) ∧
        j ≠ k ∧ (∀ a, p (hist (n+1) y) k a = none) ∧ D p j ∧
        ((∀ w, w ∈ l → ¬ Through y w n) →
          D p j → D (exchange p (hist (n+1) y) j k) k)

omit [DecidableEq K] in
theorem from_decisions {J : Type} [DecidableEq J] (dec : Tests) (ad : AD) {E : Type} {π : E → Real}
    (onto : ∀ y, ∃ e, π e = y) (hyp : Decisions π J) :
    ∃ P : Protocol Real E, P.HasProjection ∧ ∀ A, P.Determines A := by
  apply supported_protocol π dec ad _ onto
  intro g hg
  obtain ⟨l,hl⟩ := hyp g hg
  refine ⟨l,?_⟩
  intro y hy n
  apply (dec.em _).resolve_right
  intro hn
  obtain ⟨D,p,j,k,u,ne,fresh,h,move⟩ := hl y hy n
  exact collision D u ne fresh h (move (fun w hw he => hn ⟨w,hw,he⟩))

end ResponseGames.Tickets
