# Which ordinary games survive a two-move projection?

Work in ZF + AD. All references to countability allow finite and empty sets. No uniformization of arbitrary real relations is assumed.

## Result

Let a two-move protocol consist of a first move $i$, a legal response $b$, and a label $P(i,b)$ which is a complete ordinary game on the naturals played out to length $\omega$. Write $X(p),Y(p)$ for I's and II's streams in a play $p$. Assume the pairs $(i,b)$ can be injectively coded by reals. A response rule $g$ chooses a legal $b$ for each $i$.

Assume a **single** function assigns to every legal $g$ an ordinary II strategy $t_g$ such that every play of $t_g$ occurs among the $P(i,g(i))$. This includes an assignment given by a functional graph. For $x\in\omega^\omega$ let $S_x$ consist of those $y$ for which some legal $g$ satisfies, for every $i,n$, with $p=P(i,g(i))$,

$$X(p)\mathbin{\upharpoonright}(n+1)=x\mathbin{\upharpoonright}(n+1)
\quad\Longrightarrow\quad Y(p)(n)=y(n).$$

**Theorem.** Every $S_x$ is countable. See [spectrum_small](ResponseGames/Spectrum.lean). Only the projection for II is used in this bound.

Suppose additionally each first move projects to an ordinary I strategy whose plays all lift along that row. For any $y$, consider the game in which II wins just when her stream is $y$. In the ordinary game II wins by writing $y$. In the protocol I cannot win, since every row has a realization of that script. A winning II rule would put $y$ in every $S_x$. Consequently **at most countably many of these games remain determined in the protocol**. An entire closed copy of Baire space consists of counterexamples. Given a list $g_i$ covering the exceptions, set digit $2i$ to $g_i(2i)+1$ and allow all odd digits to vary. See [many_failures](ResponseGames/Loss.lean).

More generally, replace a fixed script by the instruction to follow an ordinary strategy $t$ for II. If its pullback is determined, the response of $t$ to $x$ belongs to $S_x$. This is a pointwise assertion. It does not count the functions $t$.

## 1. Partial uniformization with set witnesses

We give the details because a response rule on a space of real moves has a graph coded by a **set of reals**. An unrestricted choice of response rules indexed by reals is unavailable.

**Lemma.** If $H\subseteq R\times\mathcal P(R)$ has uncountable domain, with $R=\omega^\omega$, there are a continuous injection of Cantor space into that domain and a simultaneous selection of witnesses along the injection. In fact one set parameter suffices, with the remaining witness codes continuous in the binary input. The selected sets themselves are not claimed continuous in any hyperspace topology.

### Real witnesses

For a relation $R_0$ on two reals play the following natural-number game. At turn $n$, I gives $x(n),w(n)$ and a question about $x$ of the form “is $x(i)=j$?”. II answers yes or no. I wins if $R_0(x,w)$ and all II answers are correct. A winning strategy for I gives continuous $x,w$ in the reply stream, and $x$ separates different binary streams by the question at their first divergence.

If II wins, fix $R_0(x,w)$. At some finite history and next pair of digits, every question must receive an incorrect answer for $x$. Otherwise I can keep submitting these digits of $x,w$ and asking a question answered correctly each time. Only countably many choices of questions are involved. A blocking history and digit pair identifies at most one $x$, since a question distinguishing two candidates cannot have a wrong answer for both. Thus the domain is countable. The required countable choices for reals follow from AD by letting I name an index and II supply a witness. See [Countable](ResponseGames/Countable.lean) and [Perfect](ResponseGames/Perfect.lean).

### Comparing countable sections

If a relation $L$ on $A\subseteq R$ compares every pair in at least one direction and each lower section is countable, then $A$ is countable. Otherwise apply the real-witness game with $w$ listing the lower section at $x$ (allowing extraneous entries). Construct two answer streams in stages. On one side use a fresh question to make its resulting $x$ differ from entry $n$ of the opposite list. To do so, freeze the opposite input far enough to settle the single digit tested by the question, then answer to force disagreement. Reverse the roles and repeat for all $n$. Neither resulting real occurs on the opposite list, contradicting comparability. This is [small_lower_sections](ResponseGames/Fusion.lean).

### Passing to sets of reals

For each $A\subseteq R$, form the family obtainable from $A$ by finite compositions of the following real-coded operations. Take preimages by an I strategy played against a given input, or complemented preimages by a II strategy. These families are nested by the usual comparison game where I wins if the two produced streams have matching membership in $A,B$, respectively. An I win recovers $B$ from $A$. A II win recovers $A$ from $B$. This is the Lipschitz comparison argument, related to the [Wadge lemma](https://homepages.math.uic.edu/~shac/determinacy/determinacy2015.pdf). No well-foundedness of Wadge degrees is used.

Let $D_A$ be the set of $x$ having some $H$-witness in this family. The $D_A$ are nested and cover the domain. If all were countable, compare $y$ below $x$ when every $D_A$ containing $x$ contains $y$. This compares every pair, and each lower section lies inside any one slice containing its upper endpoint. The preceding paragraph gives a contradiction. Thus some $D_A$ is uncountable. Apply the real-witness game to the finite-composition codes over this one $A$. See [set_branches](ResponseGames/Comparison.lean).

## 2. Switching rules

Suppose $S_x$ is uncountable. Apply the lemma to $y$ and the coded graphs witnessing membership. Restrict one branch to a baseline $(y_0,g_0)$ and the opposite first branch to a family $(y_w,g_w)$ indexed injectively in its output by all $w\in R$. There is a fixed index $n$ with $y_w(n)\ne y_0(n)$ for every $w$, by the first question. The indexing uses a binary sequence of answers to all digit-equality questions about $w$. See [forked_exists](ResponseGames/Separation.lean).

For **every** nonempty $S\subseteq R$ construct a rule $g^S$. At row $i$, take the I stream of $P(i,g_0(i))$ and let $v$ be its tail after digit $n$. If $v\in S$ respond by $g_v(i)$, otherwise by $g_0(i)$. This construction makes no selection from $S$.

Let $t$ be the assigned projection. To analyze that one $S$, take any $w\in S$. Feed $t$ the first $n+1$ digits of $x$ followed by $w$. The resulting play must lift to a switched row. A baseline row would have tail $w$, forcing a switch. Hence its II digit at $n$ differs from $y_0(n)$. That digit is already fixed by the initial segment of $x$. Playing against $x$ itself must therefore also use a switched row. Its entire II stream is $y_v$ for some $v\in S$, and injectivity determines this $v$ uniquely.

This selects an element simultaneously from every nonempty real set, contradicting [ad_no_choice](ResponseGames/Shift.lean). The proof uses no simultaneous choice of the analyzing witnesses $w$. See [mix_read and no_separated_family](ResponseGames/Spectrum.lean).

## Scope

The undetermined games above have real moves in the protocol. AD concerns natural moves. This loss of determinacy blocks the proposed transfer to a contradiction in ZF + AD. The result here concerns two effective moves. The [well-founded tree theorem](Forest.md) addresses a different question and assumes real uniformization in its obstruction direction.
