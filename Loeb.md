# Simultaneous comparison tests and closed-set selection

Fix a system of open neighborhoods $U_n(v)$, one for each real $v$ and natural $n$. Each contains $v$, and all its elements agree with $v$ at digit zero. They form a local base at each point. More generally the argument only needs that whenever $x\in U_n(v)$ some $U_m(x)$ is contained in $U_n(v)$. Define a closed set by requiring each outside point to have one of its neighborhoods disjoint from the set. In the topological case, the existence of a function selecting one point from each nonempty closed set is the [Loeb property](https://www.dml.cz/bitstream/handle/10338.dmlcz/119531/CommentatMathUnivCarolRetro_46-2005-2_12.pdf).

**Theorem.** Under AD, a committed full real tree with both projections and lifts can supply a single family of winning II policies for the tests

$$ y(0)=0\quad\land\quad x\in U_n(v_i) $$

if and only if real uniformization fails and there is a selector for nonempty closed sets. Here $i$ is the opening, $v_i$ is its forecast against zero, and $x,y$ are the two output streams as in the [single-test theorem](Cover.md). A family means an assignment of policies to indices. The proof does not infer such an assignment from separate existence statements about policies on real histories.

## Extracting a selector

Given a nonempty closed $C$, modify II's policy at each opening. If $v_i\in C$, lift the script $1^\frown v_i$. Otherwise take the policy for the least index of a neighborhood of $v_i$ missing $C$. Project this policy. Choose the **least first digit** realized in $C$. On an input in $C$ with this first digit only the tagged option can produce a compatible play. Thus on the constant input with that digit, the first reply must also be one and the tail selects a member of $C$. This step uses neither AD nor a particular definition of the projection. See [Neighborhood](ResponseGames/Neighborhood.lean).

## Using a selector

Use the three-move construction with the [special option](Cover.md), now indexed by $n$. Its possible I streams are precisely $U_n(v_i)$ and the II output is zero. This supplies the test policies uniformly. Projection of I and both lifts work as before.

For a II policy inspect its answers to the canonical announcements of **all** scripts $v$. For a fixed first digit $a$ remove from its cylinder all neighborhoods requested at these announcements. The residual set is closed.

* If empty, every input in the cylinder is reachable with II writing zeros.
* Otherwise select a residual point $v$. At its canonical announcement the policy must answer normally, since every special answer there would cover $v$ itself. The ordinary strategy in that answer works on the entire cylinder.

This gives the II projection. [Loeb](ResponseGames/Loeb.lean) checks this construction, including both prefix laws.

## A countable intersection can fail

Use the usual Baire cylinders given by agreement through digit $n$. Greedily taking the least next digit with a continuation in a nonempty closed set defines a selector. Closedness puts the resulting branch in the set. Thus **one** three-move protocol has a uniform family winning every finite comparison. It even supplies a uniform policy for every relation whose section at each forecast contains some neighborhood of that forecast. The index can depend on the forecast.

The intersection of the finite objectives requires exact equality of the input and forecast, still with first II reply zero. By the single-test theorem this game is undetermined on the very same tree. This is a failure of passage to the intersection for objectives mentioning the opening, compatible with preservation of all ordinary pullbacks. See [Approximations](ResponseGames/Approximations.lean).
