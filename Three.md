# The minimum length for preserving all ordinary games

Work in ZF. A full real tree, a label at each leaf, and simultaneous projections are as in the [tree argument](Forest.md). A **lift** for one side sends each ordinary strategy to a tree policy for that side, all of whose leaf labels follow the supplied ordinary strategy. Simultaneous means that this is one function on strategies. Projection and lifting together give the equivalence of forceability in the two games for each side and each target. They also give equivalence of determinacy.

**Theorem.** Assume AD. If real uniformization **U** holds, no well-founded full real tree has simultaneous projections. If U fails, **three moves are necessary and sufficient** for simultaneous projections together with determinacy of every pulled-back ordinary game. Three moves also give simultaneous lifts. In the construction the first two output digits are settled by moves one and two respectively.

The negative implication for U is [Tree.no_projection](ResponseGames/NoProjection.lean). For two moves, [Tree.two_losses](ResponseGames/Minimum.lean) applies the [spectrum theorem](Spectrum.md) to find even a perfect set of script tests lost by the pullback. A protocol of length zero or one can be padded to two, ignoring the extra moves and extending policies by zeros. In fact if I can end at a leaf by the first move, a projected I strategy would have to have just one compatible play, impossible since II can vary the first reply.

## The third move

Take a relation $D(j,w)$ with real witnesses, all sections nonempty, and no uniformization. The challenges $j$ will be reals when U fails. The following construction works for other challenge sets too.

1. I names a real code $i$ for an ordinary strategy $s$. This commits I to the first digit $a=s(\varnothing)$.
2. II names a strategy $t$ and a challenge $j$ in a single move. Now the second digit is $t(\langle a\rangle)$.
3. I either passes or submits a witness $w$ and a stream $x$.

On a pass or a failed test, output the duel of $s$ and $t$. On a successful test, keep $t$ but replace I by the script $x$ with its first digit set to $a$. Interleave real pairs, with one flag digit for the final pass. All moves are legal.

**Project I to $s$.** Given a play following $s$, fix $t$ to write its II stream. For this fixed $t$, some challenge must defeat I's attempt to submit a witness, since success everywhere would uniformize $D$. The output is the prescribed play. The projection ignores I's last move.

**Project II using the first digit.** For each $a$, consider only II's answer to the canonical opening coding I's constant script $a$. Play the ordinary strategy in that answer whenever I starts with $a$. To reach a compatible play, use this opening, a witness to the single challenge in the answer, and the desired I stream. This needs no choice of witnesses across plays.

**Lift both sides.** I codes the strategy and always passes. II responds with the strategy and a fixed challenge. These policies work against all opponents. Projecting the lifts recovers the original compatible plays. The output map and strategy projections respect initial segments. With an inert tail, every pullback is clopen in the topology of finite move histories.

[Challenge](ResponseGames/Challenge.lean) verifies the argument with arbitrary challenges. [Three](ResponseGames/Three.lean) implements the real version and [Minimum](ResponseGames/Minimum.lean) combines the bounds. In the arbitrary-move setting one can take challenges to be nonempty sets of reals and witnesses to be members. AD supplies this failure of choice. Even then, **uniform** lifting of just II's scripts at length two is impossible by the mixing argument, as checked by `Challenge.no_two`. The stronger two-move bound for pointwise determinacy above assumes real codes.

## What can still go wrong on the tree?

Write $x,y$ for I's and II's streams in the output. The opening $i$ alone fixes I's projected ordinary strategy $s_i$. Let $x_i$ be its stream against all zeros. Give II the objective

$$ y(0)=0 \quad\text{and}\quad \operatorname{tail}(x)=\operatorname{tail}(x_i). $$

This game is **undetermined**. I cannot refute it, since the projection gives a play against zeros for each policy with opening $i$. Suppose II could force it. For each nonempty set $S$ of reals modify that policy immediately after the opening. When $w=\operatorname{tail}(x_i)$ belongs to $S$, switch to the lifted script $1^\frown w$. Otherwise keep the alleged policy.

Project the modified policy. Against any first digit its first reply must be one. Indeed I could continue with a member of $S$, ruling out the unchanged policy, and the first reply cannot depend on that continuation. Against the all-zero input the tail of II's output now selects a member of $S$, contradicting AD.

The same proof works with any observable of $x$ taking all real values after each initial digit. It uses only the projection of II, the commitment of I, and uniform lifts of the tagged scripts. It works on trees of arbitrary well-founded height. See [Disclosure](ResponseGames/Disclosure.lean).

The extra comparison uses the opening code. The hypothesis of determinacy for all pullbacks only refers to sets of the output play. This is why the two conclusions coexist without contradicting AD.
