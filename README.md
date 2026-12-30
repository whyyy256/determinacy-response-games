# Determinacy and uniform strategy projections

[中文笔记](NOTES.zh.md) · [Proof and scope](Proof.md) · [Lean audit](ResponseGames.lean)

**Unrestricted move sets.** Preserving all script tests at length two is equivalent to a local selection principle, which already permits preservation of all games. [Lean equivalence](ResponseGames/Arbitrary.lean) · [Combinatorial proof](Arbitrary.md) · [Relative independence argument](Models.md). The model argument uses external forcing results and has not been formalized.

**Definability obstruction.** Every projecting tree intrinsically defines a total real relation with no uniformization or scale. With the Martin–Steel scale theorem this excludes even presentations with graph in $(\boldsymbol\Sigma^2_1)^{L(\mathbb R)}$. [Proof and external inputs](Intrinsic.md) · [Lean certificate reduction](ResponseGames/Certificate.lean)

**Simultaneous tests.** A countable neighborhood system leads to an exact closed-set selection criterion. On a single tree, II can uniformly win every finite comparison while the intersection is undetermined. [Proof](Loeb.md) · [Lean](ResponseGames/Approximations.lean)

**Forecast comparisons.** With a fixed projected I strategy at each opening, one extra comparison test can be determined precisely at a countable covering threshold, assuming AD and failure of real uniformization. [Argument](Cover.md) · [Lean](ResponseGames/Threshold.lean)

**Three moves.** Under AD and failure of real uniformization, three real moves are necessary and sufficient for simultaneous projections preserving determinacy of every ordinary game. Both sides also have uniform lifts. Allowing a comparison with the opening can destroy determinacy. [Proof](Three.md) · [Minimum](ResponseGames/Minimum.lean) · [Separation](ResponseGames/Disclosure.lean)

**Exact bound.** Under AD a single operator can select winning online responses for all games admitting a winner with outputs in a fixed set C exactly when C is countable. If real uniformization fails, any nonempty countable C can occur as the exact set of preserved scripts. [Proof](Library.md) · [Selection](ResponseGames/Selector.lean) · [Realization](ResponseGames/Sharp.lean)

**Loss of determinacy.** Under AD, in a two-move protocol with real-coded move pairs and simultaneous projections, at most countably many of the tests “II must write this real” remain determined. The output bound also holds pointwise for strategy-following tests. [Proof](Spectrum.md) · [Lean](ResponseGames/Loss.lean)

**Classification.** Under AD, a well-founded alternating tree with real moves and real-labeled leaves admits simultaneous strategy projection for both players for some choice of tree and labels **if and only if real uniformization fails**. When it fails, two moves suffice. [Proof for arbitrary well-founded trees](Forest.md) · [Lean theorem](ResponseGames/Classification.lean)

A question about the two-move construction in D. A. Martin's [*A Purely Inductive Proof of Borel Determinacy*](https://www.math.ucla.edu/~dam/booketc/purely_inductive.pdf), pp. 454–455, motivates these results. They concern the closing **Curiosity**. The Borel determinacy theorem and its inductive proof are unaffected.

**Main distinction.** I announces an ordinary strategy and II returns a compatible play. Under AD, every fixed rule for II has a range containing all plays of some ordinary II strategy. Can one simultaneously assign such a strategy to every rule? **No.** On one explicit subfamily alone this operation is equivalent over ZF to having a choice function on the nonempty subsets of Baire space.

A different two-move construction does give a single-valued projection under AD if arbitrary move sets are allowed. It uses an extra parameter in the first move. Even a particular clopen game on the resulting tree is undetermined. This places a limit on what one can infer from that projection in ZF.

These results do not prove an inconsistency of ZF + AD. They are independently developed research notes, without a claim of priority or peer review.

## Checking the proofs

Lean 4.37.0, standard library only. With the pinned toolchain installed, run

```sh
lake build
lake env lean ResponseGames.lean
```

| Module | Main results |
| --- | --- |
| [Play](ResponseGames/Play.lean) | Natural-number games, plays against a prescribed stream |
| [Shift](ResponseGames/Shift.lean) | A block-merging proof of `ad_no_choice` |
| [Probe](ResponseGames/Probe.lean) | `pointwise`, `probe_iff_choice`, `no_uniform_projection` |
| [Protocol](ResponseGames/Protocol.lean) | `obstruction`, `no_small_protocol` |
| [Guard](ResponseGames/Guard.lean) | `constant_projection`, `guarded_undetermined`, `repair` |

The additional [comparison](ResponseGames/Comparison.lean) and [spectrum](ResponseGames/Spectrum.lean) arguments derive their partial choices directly from AD. They use the [question game](ResponseGames/Perfect.lean) and a [two-stream construction](ResponseGames/Fusion.lean).

The audited theorems use only `propext` and `Quot.sound`. AD is an explicit premise when needed. These are higher-order implications in a fragment of Lean, with a direct mathematical interpretation in ZF. No model of ZF, internal set-theoretic syntax or relative consistency theorem is formalized here. In particular Lean's ambient choice principle cannot be imported to resolve a choice problem internal to ZF + AD.

For the classification, Lean checks arbitrary well-founded full real trees, an explicit countable signature of operations, the cone argument, uniformized recursion and the two-move converse. The characterization takes type-valued excluded middle as a visible hypothesis for making a Boolean test from a predicate. The forward obstruction does not need this extra argument. The translation between restricted, infinite-play coverings and well-founded full trees is given in the mathematical account.

| Component | Source |
| --- | --- |
| Real and strategy coding | [Coding](ResponseGames/Coding.lean), [Index](ResponseGames/Index.lean), [Scripts](ResponseGames/Scripts.lean) |
| Finite terms and cone lemma | [Expressions](ResponseGames/Expressions.lean), [Cone](ResponseGames/Cone.lean) |
| Tree, strategy guide and recursive strategy | [Tree](ResponseGames/Tree.lean), [Recursion](ResponseGames/Recursion.lean) |
| Obstruction and converse | [NoProjection](ResponseGames/NoProjection.lean), [Classification](ResponseGames/Classification.lean) |
