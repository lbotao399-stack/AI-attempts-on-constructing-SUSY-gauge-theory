# Detecting the magnetic kernel with arbitrary positive physical tests

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
`overlap-adjoint-20261205`, B02 registry, C16–C17 and XuGap U03,
U14–U16 research. Adjoint overlap. Li Botao, operator. OpenAI Codex
GPT-6 `/root`, derivation, Lean formalization and checks, 29 December
2026 UTC. [Frozen input a002e876](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a002e87657453c850337ec0c5d6a2112a4485110).
No grade or independent review is claimed for this package.

**The physical test functions can be fixed before either limit.**
Take any two nonnegative nonzero smooth compactly supported functions
$f,g$ on $\mathbb R^4$ with disjoint closed supports. For each sufficiently
large auxiliary period the original P denominator and their two-source
numerator are strictly positive at all sufficiently fine cutoffs. Their
quotient divided by $(\int f)(\int g)$ has an explicit positive,
cutoff-dependent floor through every supplied auxiliary chain. The
depth needed grows at most linearly in the period index. This still
allows the floor to vanish in the limit.

## Where to read

| Lean result | What to check |
|---|---|
| [physical_response](Conclusion.lean) | First choose the physical pair, then the period and cutoff. The test location, strength and normalization are independent of the two lattice depths. |
| [Physical.running](PhysicalOrder.lean) | The same result with the original least-side prescription and bound on the initial side. |
| [fixed_response](FixedProfile.lean) | Positive microscopic readings for all nonzero nonnegative continuous profiles on the closed unit box, without a disjointness requirement. |
| [simultaneous](Conclusion.lean) | Uniformly shrinking caps for the continuum, terminal connected rows, stationary-history input and original fine reading. These caps are specified in torus units. |
| [power_law](Observability.lean) and [ordered_floor](PairBound.lean) | A lower bound on local mass on the cover for every twisted harmonic section, and its ordered four-creation consequence. |
| [magnetic_kernel](Conclusion.lean) and [magnetic_read](Conclusion.lean) | Identification of weak, smooth and closed kernels, dimension four, pole estimate and comparison with the original projected rows. |
| [Derivation](analysis.md) and [replay](replay.md) | Proof strategy, precise hypotheses, commands, staging differences and checks. |

Names local to this package are under `XuGap.MagneticGrid.Regularity`.
The starting objects are the original
[magnetic reference](../overlap_adjoint_20261205/overlap_magnetic_reference_dec28.md),
[band](../overlap_adjoint_20261205/overlap_magnetic_native_dec28.md),
[two-source law](../overlap_adjoint_20261205/overlap_magnetic_sector_dec29.md)
and [common projection and field limits](../overlap_adjoint_20261205/overlap_magnetic_limit_dec29.md).
For normalization see [Pair (1)–(3)](../mass_gap_20261227/gap_twisted_pair_dec27.md).
We use the P magnetic cocycle, periodic spin, actual half-overlap and
ordered source columns. A retains the four AP axes. Only P is
proved positive here.

## The physical statement in detail

Let $d=S.\mathrm{period}=3^e$, $e=\mathrm{periodIndex}(S.x,Y.i)$.
The microscopic side is $n=32\,3^{Y.i}d\,3^{Y.k\,Y.N(j)}$.
Place the physical origin at $o=(1/2,1/2,1/2,1/2)$ in the unit
cell. For sufficiently large $d$ put
$$
 f_d(y)=\sum_{k\in\mathbb Z^4} f(d(y-k-o)),
 \qquad g_d(y)=\sum_{k\in\mathbb Z^4} g(d(y-k-o)).
$$
[PhysicalPeriod](PhysicalPeriod.lean) and
[PhysicalSupport](PhysicalSupport.lean) prove smoothness, periodicity
and separation modulo the periods, including the cell boundary.
On the closed box the zero translate alone suffices. At the lattice
site $i$, [physical_sampling](CenterScale.lean) gives the **exact**
test $f(a_{\rm micro}(i-n/2))$ componentwise, and likewise for $g$.
The scalar multiplying the operator insertions in the source law is
unchanged. [period_pair](PeriodCell.lean) proves
$$
 d^8 \int_{\rm cell} f_d\int_{\rm cell} g_d
   =(\int_{\mathbb R^4} f)(\int_{\mathbb R^4} g)>0 .
$$
[PhysicalBumps](PhysicalBumps.lean) proves strict positivity of this
mass and constructs concrete separated pairs. This calculation uses
the Haar scaling on $\mathbb R^4$ and the original half-open unit cell.

There are common constants $c>0$ and integer $N>0$. Given the reference
choice $p$ and $f,g$, choose $L,\rho,P>0$ and integers $M_0>0,j_0$
as in [physical_response](Conclusion.lean). Set
$$
 \delta=\rho/d,\qquad
 M=M_0+\lceil P/\delta^N\rceil+1,\qquad
 j\ge j_0+(N+1)e .
$$
For every `Boxes S` and both index arguments $l,j$ with this depth,
the cutoff $u=Y.\mathrm{fixed}(l,j)$ has
$n\delta^{N+2}>P$ and $P<M\delta^N\le P+M_0+2$.
Here $l$ is the larger physical index used by the bare data.
[PhysicalDelay](PhysicalDelay.lean) uses $n\ge d\,3^j$ and a single
$j_0$ with $3^{j_0}\rho^{N+2}>P$ and the required reference delay.
[PhysicalOrder](PhysicalOrder.lean) also gives the eventual statement
on `inOrder` for a diverging cutoff read. There is no required
diagonal selection of the volume and cutoff.

Let $R_u(f_d,g_d)$ denote the source integral divided by the
vacuum integral, each with the original Haar measure. Then
$$
 0<\frac{L\,\mathrm{price}(u,p,M,c\delta^N)}{(\int f)(\int g)}
 \ \le\ \frac{R_u(f_d,g_d)}{(\int f)(\int g)} .
$$
Both sides are real. [LowerIntegral](LowerIntegral.lean) defines
`price` as the original `sectorFloor` at the indicated width with
reader lower bound
$$
 m_u^2(2\,\mathrm{complementCost}(p.D,p.s))^{-(6n^4-4)}(c\delta^N/2)
$$
divided by $e^{6\beta n^4}$. Here $m_u$ is the bare magnetic source
coefficient `u.mass`. [PhysicalPair](PhysicalPair.lean) retains
`normalized_mass` for the raw centered insertions and
[PhysicalChain](PhysicalChain.lean) proves equality with the held
integral divided by the same compensated vacuum times the physical
test mass. The statement includes every chain supplied to this
identity. It places no upper bound on the wave product.

## Distinct scopes and prior work

[PR #1491](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1491)
also proves a smooth kernel and a punctured resolvent estimate.
Its [regularity proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77bf96e6c42484dbd306731409c9aebd5c081540/n1/research/overlap_adjoint_20261205/overlap_magnetic_regular_dec29.md)
and [the independent cross-check](../mass_gap_u14_kernel_cross_review_20261229/README.md)
are prior contributions. Here scalar Fourier readings of global
twisted tests give another proof, followed by a quantitative
Carleman inequality. The [stationary comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e1fb8118ffb04275ae5ba4164b797757c8d67a3d/n1/research/overlap_adjoint_20261205/overlap_magnetic_registration_dec29.md)
and [mesh pair](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e1fb8118ffb04275ae5ba4164b797757c8d67a3d/n1/research/overlap_adjoint_20261205/overlap_magnetic_local_dec29.md)
are related work on that branch. No files from those extensions enter
this package. We use the U03 countable native row bounds directly
and track every positive profile, moving windows and the rescaling
of arbitrary compact physical inputs.

## What is still missing

The `OriginalHistory` and `NativeRows` results are uniform implications
for data satisfying the exact named constraints. They do not
construct all interacting histories. The integrated microscopic
fixed-physical-test theorem does not assume such rows. Its floor can
decay rapidly with the number of links. The simultaneous terminal
estimate at shrinking widths has its own resolution condition.
We have no proof here that the same terminal estimate holds at
every fixed physical width as $d$ grows. A uniform interacting
margin, the same-record A/P transfer and the
[actual lattice theorem](../mass_gap_formal_20261227/COMPLETION.md)
remain outstanding.
