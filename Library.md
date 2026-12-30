# Uniform selection from a fixed output set

## Two results

Write $R=\omega^\omega$. A rule $f:R\to R$ is **online** if the digit $f(x)(n)$ depends only on $x(0),\ldots,x(n)$. This is the ordinary strategy notion for player II, expressed as a function of the entire I stream. A rule wins the target $A\subseteq R\times R$ if $(x,f(x))\in A$ for every $x$.

**Selection theorem.** Fix $C\subseteq R$. For every target $A$ admitting a winning online rule with range in $C$, ask for one such rule simultaneously, by a single function of $A$. Under ZF + AD this is possible **exactly when $C$ is countable**. Even allowing the selected rules to leave $C$ does not change the boundary. The countable direction needs only ZF.

**Realization theorem.** Assume ZF + AD and failure of real uniformization. Every nonempty countable $C$ occurs as the exact set of scripts whose tests are determined in a two-move protocol with simultaneous strategy projections. Every input has the same [pointwise spectrum](Spectrum.md), namely $C$. For arbitrary targets the protocol preserves every I win, and II can force precisely the targets admitting a winning online rule with range in $C$.

Lean checks [the selection equivalence](ResponseGames/Selector.lean) and [both the exact spectrum and the forcing criteria](ResponseGames/Sharp.lean). The Lean parameter `Tests` is type-valued excluded middle. It permits testing predicates and unbounded least-number search when a witness exists. It provides no operation choosing from arbitrary real sets.

## The selection argument

### Countable lists

Fix a list $c_0,c_1,\ldots$ of streams. We will build a partial function $D$ recording winning rules for games. The construction is simultaneous over all targets, including auxiliary ones. For an input $x$, script $c$ and natural $m$, define the residual target $A[x,c,m]$ on $(u,v)$ by

$$u\upharpoonright(m+1)=x\upharpoonright(m+1)\quad\Longrightarrow\quad
((u,v)\in A\ \land\ v\upharpoonright m=c\upharpoonright m).$$

At digit $m$ we already see the new input digit and can change the output beginning at that digit. Call $c$ ready for $A$ if for every $x$, either $(x,c)\in A$ or $D$ already records a winner for $A[x,c,m]$ for some $m$.

Keep existing entries. For each new target with a ready script, take the first ready script in the list. Write it until the first recorded residual is available, then use that residual's stored rule. The latter agrees with all earlier output digits and wins $A$ at this input. If there is no switch, readiness guarantees success. Each decision through digit $n$ depends only on the input through digit $n$. This proves that the enlarged table is still sound.

The update is inflationary, but there is no need for it to be monotone on arbitrary tables. In ZF one may iterate from the empty graph with unions at limits until stabilization, by Hartogs' theorem applied to the power set of the space of graph entries. The [Lean tower proof](ResponseGames/Tower.lean) instead takes the least family of relations closed under update and unions, proves that its members are comparable by inclusion, and uses their union. The graph at stabilization is a partial function by comparability. See [Dispatch.lean](ResponseGames/Dispatch.lean).

### Why the table suffices

Suppose $f$ wins $A$ and takes only values on the list, but $A$ is unrecorded. For a finite input prefix $p$ of length $r$, consider the game restricted to inputs extending $p$, requiring both $A$ and agreement with $f$ at all digits $i$ with $i+1<r$. Call $p$ unresolved when this target is unrecorded. The empty prefix is unresolved.

For each unresolved $p$ and each script $c_j$, some unresolved extension permanently guarantees that $f$ differs from $c_j$. If a difference is already decided, keep $p$. Otherwise the first $r$ output digits of $f$ agree with $c_j$ throughout the cylinder. Since the restricted target was not recorded, $c_j$ is not ready. Choose for the argument an input $x$ witnessing this. It necessarily extends $p$, the script loses there, and none of its residuals are recorded. Let $m\ge r$ be the first difference from $f(x)$. The residual at $m$ is exactly the restricted game at $x\upharpoonright(m+1)$, which is therefore unresolved. This prefix locks in the difference.

Apply this successively to the list. Each extension is specified by its least finite code satisfying the conclusion. There is no dependent choice of real witnesses. The nested prefixes have a common extension, filling any unspecified digits with zero. Its output under $f$ differs from every stream in the list, a contradiction. This completes [the table argument](ResponseGames/Library.lean).

For any countable $C$, take a list covering it and apply the table to the target additionally requiring the output to be in $C$. This also handles the empty set.

### Uncountable output sets

Under AD the [question game](ResponseGames/Perfect.lean) supplies $b\in C$ and an injection $w\mapsto y_w$ from $R$ into $C$ whose values all differ from $b$ at a common digit $n$. For each nonempty $S\subseteq R$, permit exactly the following responses to $x$.

* Any $y_w$ with $w\in S$ is allowed.
* The baseline $b$ is allowed if the tail of $x$ after digit $n$ lies outside $S$.

Each such target has a constant winner using $C$. Given a uniformly selected online winner, consider the all-zero input. Its output cannot be $b$. Indeed, changing the input after digit $n$ to a tail in $S$ forces a different digit at $n$. Hence the selected output at zero uniquely names an element of $S$. This contradicts the consequence of AD proved in [Shift.lean](ResponseGames/Shift.lean).

## Realizing the bound

Let $C$ be the range of the given list. Fix a total relation $D$ on reals without a uniformizing function. Such a relation exists by the assumed failure of uniformization, padding empty sections if necessary.

I plays a strategy code $s$ and a parameter $j$. II can request any listed script, or supply $(w,y)$ to use an arbitrary stream $y$ if $D(j,w)$ holds. A failed test uses the first listed script. Both moves are coded by single reals, and every response is legal. The label is the ordinary play against the resulting stream.

The I projection is simply the decoded strategy. Every compatible play is possible in that row because a witness exists for its particular $j$. Conversely every output follows the row strategy, and every ordinary I strategy has a code. This proves the I forcing equivalence.

For a fixed response rule $g$, retain from its labeled range only plays with II stream in $C$. These retained plays meet every ordinary I strategy. Indeed, for a fixed code $s$ there must be some $j$ producing a listed stream, since otherwise the witnesses from all its replies would uniformize $D$. By AD, II has a winning strategy for the retained range. The selection theorem supplies the required simultaneous projection as $g$ varies. Thus every target forced by II has a listed online winner. Conversely, to use a listed online winner against a row, play it out against the row strategy and request the least index of the resulting II stream. This proves the II forcing equivalence.

The construction realizes the countability bound without putting any topological restriction on the given countable set. In particular its members need not be isolated.
