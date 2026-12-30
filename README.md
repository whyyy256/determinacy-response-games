# Determinacy and uniform strategy projections

[中文笔记](NOTES.zh.md) · [Proof and scope](Proof.md) · [Lean audit](ResponseGames.lean)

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

The audited theorems use only `propext` and `Quot.sound`. AD is an explicit premise when needed. These are higher-order implications in a fragment of Lean, with a direct mathematical interpretation in ZF. No model of ZF, internal set-theoretic syntax or relative consistency theorem is formalized here. In particular Lean's ambient choice principle cannot be imported to resolve a choice problem internal to ZF + AD.

The mathematical account handles the tree interpretation, real coding and the finite prefix requirements separately. Lean checks the corresponding two-move statements about legal moves, projections and payoffs.
