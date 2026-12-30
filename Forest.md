# Real moves, well-founded trees and strategy projection

## Statement

Work in ZF. Write $R=\omega^\omega$. Let **U** assert that every relation on $R\times R$ admits a uniformizing function on its domain. A **tree game** here is a well-founded tree where the players alternate moves from $R$, starting with I. Every nonterminal has one child for each real. Each leaf is labeled by a play $p\in R$ of the ordinary natural-number game.

A simultaneous projection assigns to **each** tree strategy an ordinary strategy for the same player. Every ordinary play compatible with the assigned strategy must occur as the label of a leaf compatible with the given tree strategy. The assignment is fixed before specifying any payoff. Equivalently, it transfers every payoff that the strategy forces. For the converse, use the set of reachable labels itself as the payoff to force.

**Theorem.** Under AD the following are equivalent.

1. Some such tree has a simultaneous projection for both players.
2. Some such tree of exactly two moves has one.
3. U fails.

The Lean statements are [Tree.no_projection](ResponseGames/NoProjection.lean) and [Tree.classification](ResponseGames/Classification.lean). For the converse the latter takes type-valued excluded middle explicitly, to turn a logical predicate into a Boolean test. In ZF this is the elementary operation of forming a characteristic function. [Tree.two_projection](ResponseGames/Classification.lean) accepts a Boolean relation directly.

The implication from (1) to (3) imposes no continuity or definability condition on the assignment of strategies or leaf labels. An ordinary projection chosen separately for each strategy, with no simultaneous function, is insufficient for the proof.

## The obstruction in the ordinary game

The proof can use ordinary Turing degrees. To make the verification self-contained, here is the smaller preorder used in Lean. Write $x\preceq y$ when a finite term in the single variable $y$ evaluates to $x$. The signature includes

* taking the even or odd subsequence of a stream,
* taking its $i$-th column, for every natural $i$, using the injective pairing $(i,j)\mapsto (i+j)^2+i$,
* playing a real-coded ordinary strategy for either player against an opponent stream and returning the complete play.

Substitution gives transitivity. Every sequence has a common upper bound by interleaving columns. The terms are explicitly indexed by natural numbers. For each $y$, diagonalization against that list produces $J(y)\npreceq y$. The current Lean construction uses explicit numerical tables and bounded parsing. None of these operations requires choosing from the set of all nonempty subsets of $R$.

Write $d\equiv e$ for mutual reducibility. A cone with base $b$ consists of the $d$ with $b\preceq d$. We use the following version of Martin's cone argument.

**Lemma.** Under AD, if $d\mapsto s_d$ is a family of ordinary strategies constant on equivalence classes, then on a cone the strategies agree at every finite position.

**Proof.** Any invariant predicate on streams is constant on a cone. Apply AD to the predicate as payoff on the whole play. If a winning strategy has code $r$, play it against any $d$ above $r$. The resulting play is reducible to $d$ by the evaluation operation, and $d$ is recoverable from it by parity extraction. Invariance gives the assertion for either winner. Countably many cones contain a common cone by countable choice for reals and the column operation. Thus an invariant natural-valued function is constant on a cone, since otherwise the complements of all its fibers contain cones. Apply this to each of the countably many finite positions. AD supplies the countable choices directly. See [Cone.lean](ResponseGames/Cone.lean). ∎

For a side $A$, denote its stream on the ordinary play $p$ by $a$ and the other side's by $b$. Consider the target

$$W_A(d,p)\quad\Longleftrightarrow\quad a\npreceq d\quad\text{or}\quad d\npreceq b.$$

No invariant family of ordinary strategies for $A$ can force $W_A(d,\cdot)$ for all $d$ on a cone. By the lemma take $d$ on the cone of agreement, also above the prescribed base and a code of the common strategy. Play against the stream $d$ itself. Then $a\preceq d$ and $b=d$, refuting the target. Individual strategies for a fixed $d$ are easy to obtain by writing $J(d)$. Such scripts depend on the representative.

## A recursion on the tree

Under U, for **every** tree as in the statement, some side $A$ has an invariant family of tree strategies forcing $W_A(d,\cdot)$ throughout a cone. We prove this using a second target $C$ on the output. At a node let $A$ be the player to move and $B$ the opponent, with respective output streams $a,b$. Continue to assign turns by parity at leaves.

First compute positive and negative labels by well-founded recursion, independently of $d$.

* At a leaf the label is positive exactly if $C(p)$ holds.
* An internal position is positive if there exist a move $x$ and a real $z$ for which the child is negative with its new target for $B$ given by

$$C'(p)=\neg C(p)\ \lor\ z\preceq b.$$

Start with the always true target. The targets that can arise are specified by a side and a finite stack of real parameters. Positions are finite sequences of reals. All contexts therefore have real codes. Use U **once for a guide** assigning witnesses $(x,z)$ to all positive internal contexts, marking negative ones separately. This avoids any choice over arbitrary sets of strategies. The original classification also uses U for a Boolean comparison table. The [intrinsic obstruction](Intrinsic.md) takes Boolean tests as an explicit logical argument and isolates a single relation.

The inductive claims are as follows. Each family of strategies is invariant as a function of $d$.

| Label | Side | Target forced for every $d$ |
| --- | --- | --- |
| Positive | $A$ | $W_A(d,p)\lor (C(p)\land u\npreceq b)$ for a fixed real bound $u$ |
| Negative | $B$ | $W_B(d,p)\lor\neg C(p)$ |

At a positive leaf take $u=J(b)$. At a negative leaf the second claim holds immediately.

At a positive internal position use the chosen move and the child's negative strategy. Its alternative to $W_A$ is $\neg C'$, which gives $C$ and $z\npreceq b$. Thus $u=z$ works.

At a negative internal position let the opponent choose any $x$. **Every** choice of $z$ now has a positive child label. Inspect the child's positive bound $v$ for $z=0^\omega$. This bound is already stored in the guide or computed at a leaf. There are two cases.

* If $v\preceq d$, use that child strategy. Outside $W_B$ it gives $v\npreceq a$, implying $d\npreceq a$ and hence $W_B$ after all.
* If $v\npreceq d$, use the child strategy for $z=v$. Outside $W_B$ it gives $\neg C$ or $v\preceq b$. The latter implies $b\npreceq d$, again giving $W_B$.

The only branch test depending on $d$ is $v\preceq d$. It is invariant, so the recursively assembled policy is invariant, including its values on unused histories. [Recursion.lean](ResponseGames/Recursion.lean) checks this explicitly.

At the root a negative label gives the result for II immediately. For a positive label take the cone above the root bound. There $u\npreceq b$ implies $d\npreceq b$, so I forces $W_I$. Any simultaneous projection would preserve invariance and transfer this family to the ordinary game, contradicting the lemma. This proves (1) implies (3).

## Two moves suffice when U fails

Take a total relation $D$ on reals without a uniformization, padding empty sections of a counterexample with all reals. I supplies a strategy code $s$ and a real $j$. II supplies reals $w,y$. Pairs are encoded by interleaving. The output is the ordinary play of the decoded strategy against $y$ if $D(j,w)$ holds, and against the zero stream otherwise.

I projects to the decoded strategy, since for the particular $j$ some valid $w$ exists. II always projects to the zero script. For each fixed $s$, some $j$ must make the rule fail its test, since otherwise its first component selects witnesses for all $j$. To lift an arbitrary ordinary play with zero II stream, fix the code of I's script for that play. This proves (3) implies (2), and (2) implies (1) directly.

## Relation to universal unraveling

This paragraph gives the mathematical translation to the [1985 definition, pp. 450–451](https://www.math.ucla.edu/~dam/booketc/purely_inductive.pdf). It is separate from the Lean theorem on well-founded trees.

If a real-move tree unravels every subset by a single covering, each fiber of the play projection is open, by considering singleton payoffs. Thus every branch has a first prefix that fixes the output. Assuming U, choose default legal moves at all finite histories. Prune at those first prefixes. The resulting tree is well-founded. Indeed, any nonempty collection of positions with no minimal element in the descendant ordering would give an infinite descending chain by uniformizing the real-coded proper-extension relation. Its union would be a branch with no deciding prefix.

Replace each illegal real move by the chosen default and keep each legal move unchanged. The full real tree of normalized plays is well-founded. To project a policy on this full tree, simulate it at legal histories while remembering its raw proposed moves. Feed legal opponent moves unchanged and normalize the policy's proposals. At histories inconsistent with this simulation and beyond the pruning front use defaults. Every compatible original-tree play then reaches an output of the full policy. Composing with the alleged covering gives the forbidden simultaneous projection.

Conversely the two-move example extends by forced dummy moves. The first output digit is known at move one, and the entire output at move two. The projected I strategy depends only on move one and the II projection is constant. This gives a 0-covering for that definition. Thus under AD, restricting the covering moves to reals makes the failure of U decisive. The [larger construction](Proof.md#5-a-construction-using-a-relation-without-a-selector) allows sets of reals as moves.

For context on cone arguments see [Slaman's lectures](https://math.berkeley.edu/~slaman/talks/slaman-boston-2012.pdf). The expression preorder and the tree argument above require no computability-theory library.
