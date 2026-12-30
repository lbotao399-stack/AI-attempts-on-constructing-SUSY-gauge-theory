# Signed finite words for the separated chiral pair

[#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · U1.U17 and U1.U18 · 30 December 2026 UTC.
Operator Li Botao. OpenAI Codex GPT-6, author. [Independent internal AI scope review](REVIEW.md).
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/d166fd5f374cb55a3659b9b37fc45402be808fea) · [PhysicalSelection](../PhysicalSelection/README.md).

## Finite signed cost

At each `ActualU1ResidualStage` the mass is the lattice spacing times `rho`, between zero and one. Use the original adjoint SU(2) overlap with periodic links and all four spin seams antiperiodic. [FiniteWords](FiniteWords.lean) joins the supplied left and right lists in that order inside `fieldWord`. The left list must already contain the physical reflection and its phases. The continuous gauge factors multiply the original gauge density and the ordered word. The resulting numerator is integrable on the compact link space.

For `ReflectedTable.raw` and the original nonzero complex denominator $Z$, the finite condition on the full signed form is exactly

$$
\operatorname{Re}\frac{\mathrm{raw}(x,x)}{Z}\le b^2
\quad\Longleftrightarrow\quad
\operatorname{Re}\bigl(\mathrm{raw}(x,x)\overline Z\bigr)\le b^2|Z|^2 .
$$

There is no positivity or invertibility condition on the finite table. The hypothesis `live` supplies $Z\ne0$.

## The limit with a moving subtraction

Fix the rotation and separation. In [GramLimit](GramLimit.lean) the fixed entries of the finite sesquilinear form $Q_j$ converge to the inner products of
$A(u,z)=u\Phi-Fz$. Here $\Phi$ is the ordered pair vector and $F$ sends subtraction coefficients to the vacuum and single fields. The subtraction space is finite dimensional. [SignedPrice](SignedPrice.lean) obtains injectivity of $F$ from `RawPair.detect` and the empty and single readings.

On a frequent set of regulator indices $j$, choose $z_j$ with
$\operatorname{Re}Q_j((1,z_j),(1,z_j))\le b^2$ for one $b\ge0$. Normalize $(1,z_j)$ to a unit vector $y_j$ and take a cluster point $(u,z)$. The finite basis expansion in `reflected_moving_entry` gives

$$
\|u\Phi-Fz\|^2
=\lim_j \operatorname{Re}Q_j(y_j,y_j)
\le |u|^2 b^2
$$

along the refined filter. If $u=0$, then $Fz=0$, hence $z=0$, contradicting unit norm. Therefore

$$
\|\Phi-F(u^{-1}z)\|\le b .
$$

`period.curry cutoff` takes the cutoff limit first at fixed period. Both limits precede the large pair parameter. The constant may depend on the rotation and must work eventually in that parameter. Conversely `reflected_price_recovery` gives a subtraction independent of both regulator indices with eventual finite cost strictly below $b^2+\varepsilon$ for each $\varepsilon>0$.

## Physical application and open estimates

[HeatOrder](HeatOrder.lean) uses the original heat matrix and translation symbol. For positive height $h$ and time difference $d$, any positive split $r,t$ with $r\le h$ and $r+t\le d$ gives the same vector. Refine two splits to their coordinatewise minima and apply heat compatibility on both sides of each matrix. The final heat factor fixes the vacuum.

[PhysicalRows](PhysicalRows.lean) constructs `PhysicalPair`. For the ground projection $E$, time-one chiral matrix $M$, vacuum $\Omega$ and the original expansion coefficient $\xi$, the earlier `PhysicalPair.roster` now gives

$$
EMEM\Omega=\xi\Omega .
$$

[Measured](Measured.lean) specializes `measured_sector` to this pair. With the conjugate Ward identity, marked history, central measure, physical catalogue and slab limits, the same selected registry $A$ almost everywhere satisfies

$$
(A.\mathrm{scalar}\ \mathrm{sc})^2=\xi,\qquad
0<\mathrm{margin}\le\operatorname{Re}\xi\le
(\operatorname{Re}(A.\mathrm{scalar}\ \mathrm{sc}))^2 .
$$

`ReflectedInputs` takes filters and a family of finite stages. It does not prove their physical calibration or cofinality. `ordered` gives positivity of the two time intervals. Shrinking geometry, the physical identification of both lists, fixed-entry convergence to the stated Gram matrix and the signed bound uniform at shrinking separation remain open. The common expansion, charge, field, marked and sector inputs also need actual suppliers. `SectorTests` is an implication. No U17 or U18 closure follows.

## Replay

Use the completed `PhysicalSelection/verify.py` output [described here](../PhysicalSelection/README.md#4-reproduction), the same pinned external libraries and a fresh scratch directory. Set `LEAN_PATH` to the absolute dependency paths only.

```sh
python3 -I -B -W error n1/research/overlap_adjoint_20261205/ReflectedPair/verify.py \
  --physical "$scratch/physical" --dependencies "$LEAN_PATH"
```

[The driver](verify.py) checks the parent plan and receipts, trusts its compiled objects, reads the [15 finite donors](finite.json) from the input Git commit, compiles those and all six local files with Lean 4.19.0 at `--trust=0 -DwarningAsError=true`, then repeats the 27 local axiom reports through `ReflectedPair.Measured`. Allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The earlier 2,926-module build is reused.
