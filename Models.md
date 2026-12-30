# An independence argument for arbitrary move sets

This is a mathematical argument using an external preservation theorem. The combinatorial implications are checked in Lean. The forcing, inner models and relative consistency argument are **not** formalized. The argument is a research draft.

Let $H$ say that a two-move protocol with arbitrary move sets has simultaneous projections and determines all ordinary pullbacks. See [the precise formulation](Arbitrary.md). We give a relative independence argument over ZF + AD. In fact the two sides can agree on the reals and their power set.

## Negative side

Pass to $M=L(\mathbb R)$ in a universe satisfying ZF + AD. This inner model satisfies AD because all plays and strategies for ordinary games have real codes. In $M$ every nonempty set is a surjective image of some ordinal times the reals. Indeed its elements occur by a bounded stage of the hierarchy and have finite definition codes using ordinals and real parameters. Equivalently one can induct up the hierarchy using finite tuples of codes, with unused codes sent to a fixed element. Thus $H$ fails in $M$ by [Tickets.no_ordinal_codes](ResponseGames/Size.lean) and [Tickets.extract](ResponseGames/Arbitrary.lean).

## Positive side

Over this ground take $\kappa=\Theta^M$ and force with the Cohen forcing adding a subset of $\kappa$ computed in $\mathrm{HOD}^M$. We use [Ikegami and Trang, *Preservation of AD via forcings*](https://arxiv.org/pdf/2304.00449), Theorem 5.1, the observation immediately following its statement in the introduction, and Case 1 of its proof, Claims 1 and 2. In the $L(\mathbb R)$ case the forcing preserves the reals and their power set, hence AD.

In ground HOD identify the coordinates via a bijection with

$$ \omega^{<\omega}\times\kappa\times\kappa. $$

Use partial binary functions of size less than $\kappa$ in HOD, equivalent to the initial segment presentation by density and regularity. Write $a_{s,j}$ for the generic subset of $\kappa$ in column $(s,j)$. Distinct columns are forced distinct by extending at a fresh ordinal. A transposition of two columns at a single finite string is a ground forcing automorphism.

In the full extension form the set $E$ of pairs

$$ (x,\langle a_{x\upharpoonright n,h(n)}:n<\omega\rangle), $$

where $x$ is a real and $h:\omega\to\kappa$ is eventually zero. The **indices are omitted** from the pair. A single column swap at a given string preserves the name of $E$ up to forced equality, because on any branch it changes at most one entry of $h$. Each individual ticket has a name fixed by all swaps away from its branch. The real and the eventually zero index sequence are both ground objects.

Let $N$ consist of sets hereditarily definable in the extension from ordinals and finitely many individual parameters in the transitive closure of $\{E,\mathbb R\}$, including $E,\mathbb R$ themselves. This is the usual HOD construction with a transitive set of allowed parameters. It is an inner model of ZF. For clarity, definability can be tested in rank segments by reflection, making the class definable using the allowed parameter set, itself definable from $E,\mathbb R$. Separation, internal power set and Replacement follow by relativizing to that class, with only finitely many parameters needed for each definition. Transitivity of the allowed parameters puts all of them in $N$. In particular $N$ contains the reals, $E$, and $L(\mathbb R)^M$. It has the same sets of reals as $M$ and satisfies AD.

Project tickets to their first component by $q$. This is a surjection in $N$. We claim every $g:\mathbb R\to E$ in $N$ has $q\circ g$ of finite range.

Fix a definition of $g$ as above. The finitely many parameters admit names supported on finitely many branches. A component of an individual ticket is supported on that branch, with ordinal and real parameters fixed. The entire sets $E,\mathbb R$ are invariant. Standard ordered-pair and sequence coding introduces no other kind of parameter in the transitive closure. For the next argument only invariance under a **single** swap off these branches is needed.

Suppose $g(u)$ has label $x$ outside this finite list. Choose a prefix $s=x\upharpoonright n$ on none of the supporting branches. Let its ticket component at $n$ be $a_{s,j}$. A condition $p$ in the generic filter forces that the formula with the named parameters uniquely defines a function and that its value at the ground real $u$ has this column at position $n$. Choose $k\ne j$ whose column at $s$ is untouched by $p$. This is possible inside ground HOD by the size bound on $p$. Swap $(s,j)$ and $(s,k)$. The transformed condition is compatible with $p$ because the only moved requirements land in a fresh column. The defining parameters are fixed up to forced equality. A common extension forces the same component equal to two distinct columns, a contradiction. This argument acts on names and conditions, without assuming automorphisms of the transitive extension.

Thus the finite list covers the labels. The list belongs to $N$, which has all reals. [Tickets.supported_protocol](ResponseGames/Support.lean) now supplies $H$ in $N$, even with real first moves.

## Scope

Starting from ZF + AD the standard inner-model and forcing arguments above give the two relative consistency directions. The positive model uses large second moves. It does not contradict the bound for real-coded move pairs, and does not yield uniform lifts of all ordinary II strategies. Nothing in the argument establishes the consistency or inconsistency of ZF + AD itself.

## Two checks on the support argument

[Swap](ResponseGames/Swap.lean) checks the compatibility calculation for partial binary functions, the resulting contradiction for a unique decision, and the abstract implication from such decision data to finite branch support and the protocol. For the application fix the definition, input, prefix and component. The decision predicate on a column index says that the condition belongs to the ground forcing and forces the specified component of the uniquely defined function value to equal that column. Two pointwise compatible ground conditions have their union as a common extension in ground HOD. Thus the forced distinctness of the columns gives the uniqueness premise. The automorphism lemma for forcing gives the movement premise. These premises are justified externally. The predicates describing ground forcing need not belong to the inner model. The finite-support conclusion about each function in the inner model is absolute and is the input to the internal combinatorial proof.

In fact $E$ is Dedekind finite in $N$. Fix a sequence of tickets and finitely many parameters defining it. Keep the exact columns occurring in the names of the individual parameter tickets, adding a supporting ticket for each isolated column parameter. A column at a particular finite string can always be included in a ticket by extending that string and using a single exceptional index. All these supporting tickets have eventually zero index sequences. If any component of an output ticket used a column outside this union, swap that single column with a fresh one at the same string, avoiding the finitely many supported columns there and the condition. The compatibility contradiction applies with an integer input. Hence each output branch is among finitely many branches, and beyond a common finite level every output column on that branch has index zero. At the finitely many earlier levels only finitely many indices are possible. Thus the sequence has finite range. This gives another application of [Tickets.conditional](ResponseGames/Size.lean). The refinement uses the eventually zero restriction on the index sequences.

### Related discussion

The possibility of adding a high-rank Dedekind finite set over a determinacy model without changing the sets of reals was already noted in [this MathOverflow discussion](https://mathoverflow.net/questions/269168/is-determinacy-on-an-infinite-dedekind-finite-set-consistent). The specific feature used here is a surjection onto all reals together with finite branch support for real-indexed families. No priority claim is made.
