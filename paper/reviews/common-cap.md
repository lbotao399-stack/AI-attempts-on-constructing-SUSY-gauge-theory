# One plaquette bound for three finite calculations

[Original regulator](../regulator.md) · [Exact checks](../check_finite.py) · [Proof replay](../verification.md)

Li Botao is the project operator. OpenAI Codex (GPT-6) wrote the revised
estimates for [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Two independent GPT-6 readers examined the proofs on 30 December 2026.
These are same-family AI reviews. No additional step receives credit.

All distances here measure the doublet operator norm of the difference
of a **fine** plaquette from the identity. At distance at most $2^{-30}$
the two-link plaquette costs $2^{-28}$ and the adjoint costs $2^{-27}$.

| Calculation | Result | Lean coverage |
|---|---|---|
| [Centered gluino](../fluctuation.md) | Both the compression and the penalized operator have real part at least $2^{-30}$. | [The joint bound](../../formal/overlay/Paper/CenterGap.lean) uses the unsigned centered row and the actual signed shifts. |
| [Constrained gauge integral](../gauge-fluctuation.md) | In the stated chart the Wilson Hessian divided by $\beta$ has spectrum in $[2^{-19},25]$. | [Counting and scalar bounds](../../formal/overlay/Paper/Straight.lean) start from the per-bond second derivative estimate and the tangent inequalities. |
| [Periodic](../index-four.md) and [one-plane twisted](../twist.md) index | A multiple of four on every positive side. | [Simultaneous choice](../../formal/overlay/Paper/Simplex.lean) assumes the event bounds and independence. The geometry and rank comparison are written proofs. [Step 4](../../formal/overlay/Paper/Step04.lean) has its own period and cutoff hypotheses. |

**First reader.** The weighted odd-sign estimate and the polar identity
give the scalar comparison $467775/524288<1$. On the gauge sides 6 and
12 the reader counted each directed link exactly three times among the
straight segments. A path can have only one free link if its other two
straight positions are on the tree. The text now states this explicitly.
The resulting curvature contribution is $6\cdot27\cdot4/9=72$,
in addition to the direct term 24.

**Second reader.** The reader checked the 595-neighbor bound,
independence from joint events on disjoint vertex sets, the normalized
edge estimate $32795/77568<3/7$ and the rank cancellation on the cover.
A check with noncommuting matrices reproduced the central sign through
all ordered squares on matter sides 1 and 2. The text now specifies
the constant phase on each seam and exhibits the side-one product.

The [earlier estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c7f0a1f7bb1ccbc24191a8307fbdb75db1d36bb1/paper/fluctuation.md)
used a term linear in the overlap norm. It required a $2^{-67}$ cap
and gave a $2^{-58}$ fermion bound. The revised range is still smaller
than $1/1000$. The quadratic calculation is for one step. It gives
no estimate on the interaction produced by iterating the step.
