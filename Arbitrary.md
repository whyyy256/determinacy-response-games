# Two moves with unrestricted move sets

Work in ZF + AD. The [countable spectrum bound](Spectrum.md) assumes real codes for the move pairs. How much of the lower bound survives when **arbitrary sets** are allowed?

## An equivalence

Use [protocols](ResponseGames/Protocol.lean) with both projections. I's announcement has a fixed projected ordinary strategy. Each legal response function for II has a simultaneously assigned ordinary strategy, every play of which occurs among the response's outputs. No lifting functions in the other direction are assumed.

The following are equivalent.

1. Some two-move protocol determines every pullback of a script test, asking II to write a prescribed stream.
2. There is a set $E$ and a surjection $q:E\to\mathbb R$ with the following choice property. There is **one operation** taking a function $g:\mathbb R\to E$ and a set $S$ of reals, returning a member of $S\cap\mathrm{ran}(q\circ g)$ whenever this intersection is inhabited.
3. Some two-move protocol with real first moves determines the pullbacks of **all** ordinary games.

Here and below the reals are Baire space. Call $e$ a ticket for $q(e)$. See [Tickets.classification](ResponseGames/Arbitrary.lean). Even in (3) there can be no uniform lift of all II scripts by [Challenge.no_two](ResponseGames/Challenge.lean).

### From script tests to tickets

Fix one II response forcing the zero stream. Such a response exists since I cannot refute a script on any row. A ticket for $y$ is a response forcing the script $1^\frown y$, paired with $y$. All values have tickets.

Given $g,S$, sample each row by the tail $u$ of the I stream on its baseline output. If $q(g(u))\in S$, use the response in ticket $g(u)$ at this row. Otherwise keep the baseline. Project the resulting response. If some $u$ hits $S$, play against an input starting with zero and continuing with that $u$. Only a switched branch is possible. The reply starts with one. It must therefore also start with one on the all-zero input. Its tail belongs to the required intersection. The proof reuses [mix_read](ResponseGames/Spectrum.lean).

### From tickets to a protocol

I names an ordinary strategy code $i$. II names a ticket $e$. The output is the duel of the decoded strategies $i$ and $q(e)$. Every play compatible with I can be obtained using a ticket for the desired II script. Either ordinary winning strategy lifts individually, since II needs just one ticket for a fixed strategy code. AD gives determinacy of all pullbacks.

The difficulty is the simultaneous II projection. Fix a response $g$. Its set $C$ of strategy codes has a choice operation on all its nonempty subsets by (2). It is countable by [no_escape](ResponseGames/Escape.lean), applied to the function on $A$ choosing from $C\setminus A$ whenever possible. No enumeration uniform in $g$ has been obtained.

Let $A(x,y)$ mean that the interleaving of $x,y$ occurs in the range of this response. AD supplies some winning online rule for $A$, since every ordinary I strategy is met. Each output agrees on the current input with one of the strategies coded in $C$. The strategy used for comparison can depend on the entire input.

**Selection lemma.** A choice operation on $C$ suffices to select a winning online rule uniformly for all such $A$, also uniformly in the supplied $C$ and choice operation. In the [dispatch proof](Library.md), replace constant scripts by the online functions coded in $C$. At each growth stage use the given choice operation on all ready codes. Follow the selected online function until the first available handoff. Digit decisions still depend only on the input seen because the comparison function is itself online. Take the union of the canonical tower of stages. To verify completeness for this individual $C$, fix any enumeration. The successive prefix extensions in the original argument now force disagreement with the next online function on a known digit. The disagreement persists throughout the cylinder. An unrecorded winner would give a branch disagreeing with every template, impossible.

Only correctness uses an enumeration. [Template](ResponseGames/Template.lean) and [Routing](ResponseGames/Routing.lean) formalize this distinction. Applying the selection lemma to $A$ gives the projection in [Tickets](ResponseGames/Tickets.lean).

## Bounds on the ticket set

Every function $F:\mathbb R\times\mathcal P(\mathbb R)\to E$ can witness $q(F(y,A))=y$ for at most countably many different $y$. Indeed on a fixed [comparison slice](ResponseGames/Comparison.lean), both $y$ and the parameter for $A$ can be combined into one real. The choice property bounds the resulting image by a countable set. The small-domain lemma now applies. In particular no ordinal times the power set of the reals can map onto $E$, since one could minimize the ordinal index for each pair $(y,A)$.

Conversely, it suffices that $q\circ g$ has finite range for every $g$. Select the lexicographically first element of the required finite intersection. A finite branch support condition sufficient for this argument is proved in [Support](ResponseGames/Support.lean). A separate sufficient condition is Dedekind finiteness of $E$ together with surjectivity. In [Size](ResponseGames/Size.lean), every subset of the image is closed in this case. Otherwise countable choice for real inputs approaching a missing limit produces a sequence of tickets with no value repeating arbitrarily late.

See the [model argument](Models.md) for why the unrestricted form of the two-move question can differ between universes.
