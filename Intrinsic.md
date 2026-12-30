# A definability obstruction from a single labeled tree

Assume ZF + AD. Use full well-founded alternating real-move trees whose leaves carry ordinary plays, as in the [cone argument](Forest.md). For a tree $T$ its **presentation** $P$ is the total function on finite real histories returning either the label at the first leaf reached or a symbol for an internal node. Extend past a leaf by repeating its label. Use the usual real codes for finite sequences and disjoint unions.

**Result.** If $T$ admits simultaneous strategy projections for both players, a particular total relation $D_T$ on pairs of reals, defined from the presentation alone, has no uniformization and admits no scale. Membership and nonmembership each have a certificate consisting of a single set of reals, with a projective verification relative to the presentation. The projections themselves can have arbitrary complexity.

**Consequence using the Martin–Steel theorem.** No such presentation has graph in $(\boldsymbol\Sigma^2_1)^{L(\mathbb R)}$. In particular, no projective presentation works, even for trees of unbounded finite branch length. This applies also in an outer AD universe with extra sets of reals and candidate projection maps missing from $L(\mathbb R)$.

## The intrinsic obstruction

Use the finite-term degree relation of the [tree proof](Forest.md). Its comparison is Borel: one existential natural-number quantifier over finite terms followed by equality of two streams. Evaluation of any fixed term is continuous. The escape function is now explicit by bounded parsing of term codes and diagonalization. Joining a sequence of codes and coding a strategy are also explicit. The countable intersection argument for cones needs only countable choice for reals, obtained from AD. These changes remove the use of U from the cone lemma. See [Expressions](ResponseGames/Expressions.lean) and [Cone](ResponseGames/Cone.lean).

An input to $D_T$ encodes a history $h$, a side $a$ and a finite stack $c$ of reals. An answer is either a pair $(x,z)$ or a blank. Define the Boolean table $B(h,a,c)$ by the following equations.

* At a leaf evaluate the finite target for $(a,c)$ on the recorded label. In detail, the empty target is true. For a stack with head $z$, negate the tail target for the opposite side, then take its disjunction with $z\preceq$ the output stream of side $a$.
* At an internal node the entry is true exactly when some $x,z$ give a false entry at $(h^\frown x,1-a,z^\frown c)$.

An answer at a leaf is unrestricted. At an internal node accept a pair when the corresponding child entry is false. Accept a blank exactly when the current entry is false.

The equations have a solution by well-founded recursion. Induction proves uniqueness. Repeating the leaf labels handles all histories past termination. Hence $D_T$ is total. To certify either an accepted or a rejected answer, exhibit a table, check every local equation, and check the answer against that table. All arguments to the table have real codes, so its graph is represented by a set of reals. The formula checking the equations uses only real and number quantification relative to the table and presentation. One may also existentially supply the presentation, requiring every entry to agree with its given single-valued total graph. [Certificate](ResponseGames/Certificate.lean) checks existence, uniqueness, the positive graph reduction and both answer tests.

A uniformizer would give the guide used in the recursive construction. The comparison table needs only truth values, supplied in Lean by the explicit argument `Tests`. The resulting invariant strategy family would violate the cone lemma after projection. Thus AD alone rules out a uniformizer for this specific relation. See [Intrinsic](ResponseGames/Intrinsic.lean) and [NoProjection](ResponseGames/NoProjection.lean).

[Scale](ResponseGames/Scale.lean) checks a sufficient fragment of the scale argument. In a nonempty section, successively minimize the next norm and then the next digit, keeping all ties. Each finite stage stays nonempty. The fixed digits define a single stream, uniformly in the section parameter. For the correctness proof at a fixed section, take a point at each finite stage by countable choice for reals. These points converge to the stream and every norm stabilizes. The scale condition puts the stream in the section. Therefore even this fragment of a scale is impossible for $D_T$.

## The external set-theoretic step

This part uses established theorems outside the Lean development. Work in $M=L(\mathbb R)$. It satisfies AD, since all ordinary strategies and counterplays have real codes. Dependent choice in $M$ follows from [Kechris](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/axiom-of-determinacy-implies-dependent-choices-in-lr/89D5A8B9741655942B9011CAC87BE932). We use the identification of the pointclass $(\boldsymbol\Sigma^2_1)^M$ with sets of reals definable over $M$ by a set-theoretic $\Sigma_1$ formula with real parameters and the reals as a named set. See [Jackson, *Structural Consequences of AD*, §2, p. 30](https://sites.math.unt.edu/~sjackson/papers/strad_27.pdf#page=30) for this identification via $\Sigma_1$ reflection and the scale theorem. The [Martin–Steel theorem](https://assets.cambridge.org/97811070/33405/excerpt/9781107033405_excerpt.pdf#page=6), Theorem 1.7, gives scales for this pointclass.

Suppose the presentation graph is in that pointclass. It belongs to $M$. The tree of internal histories is well-founded there by downward absoluteness, so the recursion has a table in $M$. Its equations are absolute since the two universes have the same reals. Uniqueness identifies that table with the external one.

For the complexity calculation, existentially supply the total presentation and the certificate table. Require each proposed presentation entry to satisfy the graph definition. The graph occurs only positively. The universal check over histories is bounded by the set of finite real sequences. Collection in $M$ bounds the witnesses for these graph checks in one set, keeping the entire formula $\Sigma_1$. This uses no simultaneous choice of witnesses. All other checks are bounded set-theoretic formulas with the reals, natural numbers and finite codes available. Thus $D_T$ belongs to $(\boldsymbol\Sigma^2_1)^M$. The same argument works for its complement.

A scale in $M$ gives a uniformizer there. The function still selects from the same total relation in the outer universe. This contradicts the intrinsic obstruction, which made no assumption on where the projections live.

### Applications and limits

* For any fixed finite length, a projective output map would give a projective presentation. In this case one can also expand the finite recursion and use [projective uniformization](https://www.math.ucla.edu/~ynm/lectures/dst2009/dst2009.pdf#page=254).
* For full infinite real plays, suppose a map to ordinary plays has open fibers in the topology of finite real-move histories and a projective graph on real codes. The predicate that a prefix fixes its output is projective by quantification over continuations. Prune at the first such prefix. In $M$, dependent choice gives well-foundedness since an infinite branch avoiding the pruning front is impossible. A rank function in $M$ witnesses well-foundedness externally. Extend any pruned policy by zeros to transfer simultaneous projections to the pruned tree, contradicting the result.
* The argument does not give a uniformizer for arbitrary presentations. The constructions using a relation without a selector can have high complexity. Consequently the obstruction gives no contradiction in ZF + AD.

The formal boundary is the implication `Tree.graph_obstruction` and the two local certificate equivalences. The interpretation of the formulas in pointclasses, inner model argument and cited scale theorem are mathematical arguments outside Lean.
