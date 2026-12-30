# Choosing strategies from response ranges

## 1. Setup in ZF

Write $R=\omega^\omega$. A play is a single stream $p$, with I moving at even indices and II at odd indices, starting at 0. If I uses strategy $s$ and II supplies stream $y$, write $[s,y]$ for their unique play. Use $[s]$ or $[t]$ for the compatible plays of a strategy of I or II. Strategies can be coded by reals since finite positions admit an explicit enumeration.

In [Martin's 1985 article](https://www.math.ucla.edu/~dam/booketc/purely_inductive.pdf), p. 450, the projection condition requires all plays of the projected strategy to lift. In the final example on pp. 454–455, I names $s$, then II names a play compatible with $s$. Equivalently II names $y$. Further moves are immaterial. A rule $F$ for II has range of projected plays

$$H_F=\{[s,F(s)]:s\text{ an I strategy}\}.$$

Under AD, for each $F$ there is a $t$ with $[t]\subseteq H_F$. Indeed, let I try to stay outside this range. Against any $s$, the response $F(s)$ refutes that attempt. Determinacy gives II the desired $t$.

The distinction arises in requiring a single function $F\mapsto t$. The input is itself a function on strategies. Uniformization of relations on $R\times R$ does not directly provide this function. The following argument excludes it even if that uniformization principle is added to AD.

## 2. A family with exact choice strength

Split a play into I's first digit $a$, II's stream $y$, and the remaining I stream $x$. For a strategy $s$ let $u_s$ be the $x$ produced when II plays only zeros. For a nonempty $S\subseteq R$, use

$$F_S(s)=
\begin{cases}
1^\frown u_s & u_s\in S,\\
0^\omega & u_s\notin S.
\end{cases}$$

No member of $S$ has been chosen. The range has the exact description

$$H_{F_S}=\{(a,y,x): y=0^\omega,\ x\notin S\}
\;\cup\;\{(a,y,x): y=1^\frown w,\ w\in S\}.$$

For the second set, let I start with $a$, then write $w$ after a first II digit of zero and $x$ after a first II digit of one. The zero case uses a fixed script for I. The reverse inclusions follow from the definition of the response.

Any $w\in S$ gives an ordinary II strategy writing $1^\frown w$ whose outcomes lie in the range. Conversely, any such strategy must begin with 1 after **every** $a$. A zero would let I continue with any member of $S$, contradicting the description of the range. Other first digits are unavailable. Consequently reading the tail of II's output against the all-zero I play recovers a member of $S$.

These transformations are uniform. Simultaneous selection of strategies indexed by nonempty $S$ is therefore equivalent to a choice function on all nonempty subsets of $R$. For a map indexed by the rules themselves, simply precompose with $S\mapsto F_S$. Conversely $F_S$ determines $S$ by evaluation on scripted I strategies. This argument also works for any specified subfamily with its corresponding choice problem.

## 3. Why AD rules this out

Here is a direct game argument, included to avoid any implicit appeal to choice or regularity. Given a stream $p$, regard digit $p(n)$ as a block of length $p(n)+1$, and write $e_p(n)$ for the sum of the first $n$ lengths. Two streams are equivalent if some tails of their endpoint sequences agree, allowing different starting indices. For a selector of nonempty subsets of $R$, choose $r$ from the equivalence class of $p$. Color $p$ by whether the starting indices $a,b$ in such an agreement with $r$ have the same parity.

Strict increase makes the difference $a-b$ unique, as can be seen by aligning any two comparisons far enough along the sequences. Merging adjacent blocks preserves the class and changes the color. For any I strategy play two copies of it. The two plays are

    A = (a, b, c, d, e, f, ...)
    B = (a, b+c+1, d, e, f, ...).

Choose $b$ freely, let I produce $c$ on A, give the merged digit to B, and from then on feed each copy's move to the other. For a II strategy use instead

    A = (a, b, c, d, e, f, ...)
    B = (a+b+1, c, d, e, f, ...).

Choose $a$, let II produce $b$, then start B. Thus each strategy of either player admits plays of opposite colors. AD rules out the selector.

The argument only uses selection on the indicated classes. Each is countable in ZF. Given one member, another is specified by two finite indices of agreement and its finite prefix. No simultaneous enumeration of all classes is being assumed.

## 4. Two effective moves

Allow I a move $i\in I_0$ with a projected strategy $s_i$. II makes a legal move $b$ and the output is a play $P(i,b)$. Suppose

1. For every $i,y$ there is a legal $b$ with $P(i,b)=[s_i,y]$.
2. Each legal II rule $g$ is assigned a strategy $t_g$ all of whose plays are among the $P(i,g(i))$.

Under AD the witnesses in (1) **cannot be chosen simultaneously**. Otherwise write $L(i,y)$ for the table of witnesses. For any $F$ the legal rule $g_F(i)=L(i,F(s_i))$ satisfies $[t_{g_F}]\subseteq H_F$, contradicting §2–3. In particular, under real uniformization this excludes two effective moves with both move sets coded by reals. Tuples of reals are encoded by interleaving, and a partial domain can be padded with a default real outside it.

This obstruction is specific to this protocol structure. No reduction of arbitrary longer games to two moves is assumed.

## 5. A construction using a relation without a selector

Take any total relation $D\subseteq J\times B$ with no choice function. Under AD one can take membership between nonempty sets of reals and reals. I plays $(s,j)$. II can pass, or give $(b,y)$ with $D(j,b)$. On a pass the output is $[s,0^\omega]$, otherwise $[s,y]$.

* Project I to $s$. All compatible plays lift since for this single $j$ a witness exists.
* Project **every** II rule to the all-zero strategy. For each fixed $s$, some $j$ must elicit a pass. Otherwise the first coordinates of the replies give a selector for $D$.

These are single-valued projections. To obtain the tree of the 1985 definition, append forced moves forever after the second move. The output's first digit is fixed by the first move and its whole value by the second, so the prefix requirement holds. The first move of a lifted I strategy determines its entire projection, and the II projection is constant. At length zero the empty prefix is unique. Every inverse image of a payoff is clopen. This verifies the extra tree conditions for a 0-covering in that definition.

There is a cost. In the lifted game where I wants the first II digit of the output to be zero, I can always be defeated locally with a witness for $j$ and a stream starting in 1. A II winning strategy would have to avoid every pass, which would select from $D$. Thus this two-move game is undetermined. Ordinary AD only speaks about natural-number moves. The construction makes no use of a blanket determinacy claim for clopen games on arbitrary move sets.

## Formalization boundary

In Lean a padded strategy can have irrelevant entries off valid prefixes. Restricting to finite histories and extending by zeros are canonical operations. All sample and play operations use only valid prefixes. The coding of actual tree strategies into these functions and the translation to a padded tree in §5 are mathematical arguments. Graphs with existence and uniqueness proofs encode functions when extracting a value from a proposition would otherwise require a choice operator. In ZF such graphs are functions.

For relative consistency background see [Schindler and Steel on the strength of AD](https://ivv5hpp.uni-muenster.de/u/rds/AD_skript.pdf). Nothing above challenges the derived-model direction of Woodin's theorem.
