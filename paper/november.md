# What survives the change from chiral SU(5) to adjoint SU(2)?

[Regulator](regulator.md) · [Locality](locality.md) · [Fermion integral](sources.md) · [Steps](claims.json) · [Occupied phase](frames.md) · [Running projection](running-band.md) · [Insertion transfer](transfer.md)

The finite calculations start with [*Continuum Yang–Mills Theory*, §116, pp. 926–933](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=926).
The [Lean input](../formal/upstream.json) is a separate object. A calculation
below checks the indicated mathematical claim. It gives no credit for any
subsequent estimate that uses the claim.

| November argument | Result for this regulator |
|---|---|
| 116.1, color and generation | The index and the cubic trace must be recomputed. The center allows a mass. |
| 116.2, plaquette action | The sixth-order vanishing holds in the source variables. The target uses the direct Wilson factor. |
| 116.3, Wilson gap | The same argument works with explicit constants and either one or two links per hop. |
| 116.4, local expansions | Row, column and site sums converge at a common positive rate, including fixed orders of link differentiation. |
| 116.5 and (116.10)–(116.11), pairing | The SU(5) congruence works. Its phase prescription is unnecessary for the real adjoint. The [signed identity](occupied.md) also fixes the phase through a zero. |
| 117.1–117.4, [occupied phase](frames.md) | The conditional frame law, the unsquared Pfaffian transition and its local derivative work at the stated small curvature. The adjoint has a fixed pairing. |
| §§120–122, [finite fit](tuning.md) | Holomorphy on the enlarged trial box gives a coupling derivative within $1/799$ of one. The functions being fitted stay fixed. |
| (122.6) and (122.7), [gauge determinant](gauge-endpoint.md) | The slab and radial cutoffs have the same logarithm. The endpoint values have a finite difference at zero. |
| §123, [one real argument](selection.md) | [Separate replay](verification.md#the-november-analytic-lemmas) checks the original logarithmic estimate. The new exponential moment requires the same disk and lower point. |

## Color and masses

**Lemma 116.1, p. 927.** In (116.1), $V=\mathbb C^5$ is the defining
representation and a generation has color space $\bigwedge^2 V\oplus\bar V$.
For a traceless anti-Hermitian $T$ let $x_i$ be its five eigenvalues.
The diagonal torus acts on distinct weight lines in each summand. Permutation
matrices, corrected to determinant one by a diagonal unitary, permute those
lines transitively. A torus-invariant subspace is a sum of weight lines,
as seen by integrating against each character. Invariance under the whole
group therefore forces either zero or the whole summand.

A central fifth root of unity has powers $2,-1$ on the two summands.
They differ modulo five. A bilinear without conjugation has power
$4,1$ or $-2$, all nonzero modulo five, even between different generations.
Conjugating one argument replaces the sum by the difference, permitting
arbitrary generation matrices within one color representation. Commutation
with all pairwise sign flips kills the off-diagonal entries of a generation
matrix, and permutations equate its three diagonal entries.

An intertwiner from the adjoint to the endomorphisms takes a diagonal
$T$ to a diagonal matrix. The permutations fixing the pair $\{i,j\}$
force its corresponding entry to be a linear combination of $x_i+x_j$
and the sum over the other three colors. Tracelessness reduces this to a
single coefficient times $x_i+x_j$. The same argument leaves just $x_i$
for a singleton. Transitivity makes the coefficient common to all entries.
Diagonalization and complex linearity give multiplicity at most one. The
nonzero representation differential gives equality.

In the sums below the pair labels run over the ten distinct unordered
pairs of colors. Each color occurs four times. Since the sum of the $x_i$
vanishes,

$$
\begin{aligned}
\sum_{\substack{i<j\\\text{color pairs}}}(x_i+x_j)^2
 &= (4-1)\operatorname{tr}_V T^2,\\
\sum_{\substack{i<j\\\text{color pairs}}}(x_i+x_j)^3
 &=4\operatorname{tr}_V T^3+
 3\sum_{\substack{i\ne j\\\text{ordered colors}}}x_i^2x_j
 =(4-3)\operatorname{tr}_V T^3,\\
\sum_{\substack{i,j\\\text{ordered colors}}}(x_i-x_j)^2
 &=10\operatorname{tr}_V T^2 .
\end{aligned}
$$

The antifundamental contributes $\operatorname{tr}_V T^2$ and
$-\operatorname{tr}_V T^3$. At $-\operatorname{tr}_V T^2/5=1$ the negative
quadratic traces are $20$ per generation and $50$ for the adjoint.
The cubic trace cancels generation by generation.

For [the SU(2) adjoint](regulator.md#1-color-factors), one gluino has
quadratic trace four times the doublet trace and zero cubic trace.
The center acts by one. The invariant symmetric color form times a skew
spin form gives a nonzero Grassmann bilinear. A mass exclusion here needs
the [axial identity and its index hypothesis](sources.md#axial-rotation).

## Plaquette normalization

**Lemma 116.2, p. 928.** The ordered product $U_p$ in (116.3) transforms
by conjugation at its base vertex. Reversal takes the inverse up to
conjugation. Both preserve the Frobenius distance from one, and the
traceless anti-Hermitian part $F$ changes sign on inversion. Thus the
mask, $w$, and the two even traces in $Q$ have the stated symmetries.
Translations and axis permutations only relabel plaquettes and orientations.
Complex conjugation preserves both real traces.

For $X$ traceless anti-Hermitian, the traceless projection $\Pi$ subtracts
one fifth of the trace times the identity. With $u=e^{tX}$, equation (116.4)
gives $F(u)=\Pi\sinh(tX)$. Odd powers through degree five are
$tX+t^3\Pi(X^3)/6+t^5\Pi(X^5)/120$. The entries below are Taylor
coefficients, with the factorials already divided out.

| Function | $t^2$ | $t^4$ | $t^6$ |
|---|---|---|---|
| $w(u)=1-\operatorname{Re}\operatorname{tr}(u)/5$ | $-\operatorname{tr}X^2/10$ | $-\operatorname{tr}X^4/120$ | $-\operatorname{tr}X^6/3600$ |
| $\operatorname{tr}F(u)^2$ | $\operatorname{tr}X^2$ | $\operatorname{tr}X^4/3$ | $2\operatorname{tr}X^6/45-(\operatorname{tr}X^3)^2/180$ |
| $\operatorname{tr}F(u)^4$ | $0$ | $\operatorname{tr}X^4$ | $2\operatorname{tr}X^6/3-2(\operatorname{tr}X^3)^2/15$ |

For example the sixth coefficient in the second row is
$\operatorname{tr}(X\Pi(X^5))/60+\operatorname{tr}(\Pi(X^3)^2)/36$.
Substitution into $Q(F)=-\operatorname{tr}F^2/10+\operatorname{tr}F^4/40$
gives $-1/30+1/40=-1/120$ at fourth order. The constant and odd
coefficients vanish. Polarization for arbitrary $X$ kills all derivatives
of $w-Q$ through order five. The chain rule pulls the vanishing back to
four links with $U_p=1$. The sixth coefficient of the difference is

$$
-\frac{\operatorname{tr}X^6}{80}+
 \frac{(\operatorname{tr}X^3)^2}{360}.
$$

This is generally nonzero, for example $1/40$ for
$X=\operatorname{diag}(\mathrm i,-\mathrm i,0,0,0)$.
In [the target](../formal/overlay/Paper/Target.lean) the factor is
$e^{\beta\operatorname{Re}\operatorname{tr}U_p/2}c(U_p)$.
For SU(2) the two eigenvalues are $e^{\pm\mathrm i\theta}$, so the
exponent equals $\beta-\beta\|1-U_p\|_{\rm op}^2/2$ exactly.
The [SU(2) polynomial](gauge-weights.md#the-polynomial-for-one-plaquette)
gives the exact difference $w-Q(F)=r^6(8-r^2)/128$ in this
normalization. Its local sixth-order zero does not control the
[probability of the sharp set](support.md).

## Gap, locality and the free pole

**Lemmas 116.3–116.4, pp. 929–931.** For unitary $g$, the change in
$g\otimes g$ is $(g-1)\otimes g+1\otimes(g-1)$. Its restriction to the
exterior square has norm difference from one at most $2\|g-1\|_{\rm op}$.
The conjugate fundamental costs one such difference. A direct sum takes
the maximum. The source bound $r(U_p)\le\tau$ gives
$\|U_p-1\|_{\rm op}\le\sqrt5\,\tau$ by the Frobenius norm.
The [four swaps and Wilson square](regulator.md) therefore give, in the
source theory, $H_W^2\ge(1-240\sqrt5\,\tau)1$ for two links and
$H_W^2\ge(1-60\sqrt5\,\tau)1$ for one. The target has a different cap in
operator norm and gives $H_W^2\ge(19/25)1$.
The [local expansion proof](locality.md) derives the three sums, including
the change of rate for inversion. It uses no hypothesis about the inverse of
the massless overlap operator.

For the occupied projection $P=(1+\operatorname{sign}H_W)/2$ in (116.7),
$\operatorname{sign}(H_W)P=P$, so $D_{\rm ov}P=(1+\gamma_*)P/2$.
For the free symbol (116.8), $p$ denotes the four matter momenta,
$b(p)=-1+\sum_{\substack{\mu=0,\ldots,3\\\text{axes}}}(1-\cos p_\mu)$
and $S(p)=\sum_{\substack{\mu=0,\ldots,3\\\text{axes}}}\sin^2p_\mu$.
Clifford multiplication gives

$$
D_{\rm ov}(p)^\dagger D_{\rm ov}(p)
=\tfrac12\left(1+\frac{b(p)}{\sqrt{b(p)^2+S(p)}}\right)1 .
$$

A zero requires $S=0$ and $b<0$. With $r$ entries equal to $\pi$ at a
corner, $b=2r-1$, leaving only the origin. There $P=(1-\gamma_*)/2$
and $\partial_{p_\mu}D_{\rm ov}=\mathrm i\gamma_\mu/2$.
Antiperiodic momenta satisfy $e^{\mathrm iNp_\mu}=-1$, excluding zero
for every finite $N$. This is the free background used in the
[positivity proof](sources.md#why-the-denominator-is-nonzero).

## Checking the November release

The [release commit](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0)
contains two entry points. The challenge states the proposition with
a placeholder. The solution has to prove the same proposition without
importing the challenge.

I checked the committed manifest against the Git tree and all 16,543
listed files. I recomputed the sorted source roster from their bytes.
Its SHA-256 equals the published
`cdf16ce9d48a838d0696eb8865025015fe019ed99f3aed993100838b60724d2a`.
[Lean's header parser](Release.lean) then read all 16,523 source files.
Tracing imports from each entry point **before consulting its list**
gave these counts, excluding Lean and Mathlib.

| Entry point | Reachable project modules | Difference from the published list |
|---|---:|---:|
| `SU5ExactJointChallenge` | 16,451 | 0 |
| `SU5ExactJointSolution` | 16,522 | 0 |
| Common to both | 16,450 | |

Both reach `SU5ExactJointTarget`. The only file exclusive to the reference
is the challenge. The 72 files exclusive to the proof include the solution.
In particular, the reference placeholder cannot be imported through an
intermediate file of the solution.

The [archived log](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/verification/comparison.log)
matches the digest in the acceptance record. It starts with a warning
that sandboxing was disabled and ends with both kernels accepting.
The [release README](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/README.md#verification-record)
attributes the warning to the inner sandbox and describes an outer one.
The files alone cannot verify those runtime conditions. I did not
regenerate either full entry point's export. I separately
[rebuilt the original finite theory](chiral-source.md#what-the-kernels-checked)
through the phase and reflection theorems and replayed its selected
closure in both kernels. The results give no transfer of the
continuum theorem to adjoint matter.

The two commands below reproduce the checks from a directory prepared
by `formal/setup.sh`. Use a fresh destination for the optional staging run.
The [first command](check_release.py) is independent of the upstream driver.

```sh
python3 -I -B paper/check_release.py /tmp/susy-step02
python3 -I -B /tmp/susy-step02/upstream/tools/verify --stage-only /tmp/su5-staging
```

## Which declarations does Step 2 use?

The formal argument starts with [the two consecutive links in
`fermionLinks`](../formal/overlay/Paper/Functional.lean). The product is a
**single** link at the spacing of the gluino. [`loop_split` and
`wilsonFamily`](../formal/overlay/Paper/Wilson.lean) show that its adjoint
plaquette error is at most $8/1000$ wherever the weight is nonzero.
[`Paper.step02`](../formal/overlay/Paper/Step02.lean) takes a field with
adjoint plaquette error at most $1/60$ as input. That theorem starts
*after* the comparison of spacings.

| Calculation | Declarations used in the proof of `Paper.step02` |
|---|---|
| Compare the two path orders, including both seam signs | [`shiftNear`, `band`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Frame.lean#L92-L125) |
| Bound each of six axis pairs below by $-5\epsilon$ | [`cross_bound`, `gap`, `bounded`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L163-L236) |
| Square the sign and use $D=(1+\gamma_5\operatorname{sign}H)/2$ | [`gw`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L57-L64) |
| Truncate the series and bound its tail on the lattice | [`approximateLocal`, `cost_approx`, `locality`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Local.lean#L112-L146) |

Here $\epsilon$ bounds the norm of a shift commutator. The argument in
[the regulator calculation](regulator.md#3-the-lower-bound-without-a-square-root-loss)
retains $1/125$. The Lean statement uses $1/60$ and gives
$H^2\ge1/2$. The last estimate in the table concerns the **projector**.
The identity $D=(1-\gamma_5)/2+\gamma_5P$ transfers its off-diagonal
estimate to $D$ since $\gamma_5$ is diagonal with entries $\pm1$.

### How to replay the proof

From the repository root, use a new directory for the first command.
An existing directory from the same revision needs just the second.

```sh
sh formal/setup.sh /tmp/susy-step02
python3 -I -B paper/check_november.py /tmp/susy-step02
```

[The driver](check_november.py) checks the upstream and package revisions
and compares the project sources with a fresh application of the port.
[The Lean trace](November.lean) follows constants in both the type and
proof of `Paper.step02` through the local and November modules. It checks
that the nine declarations above actually occur. It also checks the
axioms of all ten theorems through their full dependencies.

On 30 December 2026, Lean 4.32.0 found 14 referenced `YM` modules.
All 14 matched the pinned November files byte for byte. Lean's
`leanchecker` replayed those modules and `Paper.Step01`, `Paper.Step02`
against their imports. The ten axiom lists contained exactly
`propext`, `Classical.choice` and `Quot.sound`. This uses the original
Lean kernel. It leaves the fine-link comparison, the stronger
[link derivative bounds](locality.md) and the later construction outside
this particular replay.

## Pairing and phase

**Lemma 116.5, pp. 932–933.** In (116.9), $W_u v=u\wedge v$ and $B_u$
extracts the oriented volume coefficient of $\xi\wedge\zeta\wedge u$ for
two bivectors $\xi,\zeta$. Swapping them has sign $(-1)^{2\cdot2}=1$.
The overline on the upper-left block matters.

$$
M(u)=\begin{pmatrix}
\overline{B_u}&W_u\\
W_u^T&-\bar u\bar u^T
\end{pmatrix}.
$$

Volume preservation gives
$(\bigwedge^2g)^T B_{gu}(\bigwedge^2g)=B_u$.
Conjugation and unitarity give
$\overline{B_{gu}}=(\bigwedge^2g)\overline{B_u}(\bigwedge^2g)^T$.
Also $W_{gu}=(\bigwedge^2g)W_u\bar g^T$. The last block transforms by
$\bar g$ on both slots. These are precisely the four blocks of
$\rho_1(g)M(u)\rho_1(g)^T$ for $\rho_1(g)=\bigwedge^2g\oplus\bar g$.

At $u=e_1$ the six bivectors avoiding $e_1$ undergo three complementary
signed transpositions. Four more transpositions pair $e_1\wedge e_j$
with $\bar e_j$ for $2\le j\le5$. The remaining $\bar e_1$ has sign
$-1$. Thus the symmetric matrix is unitary with determinant
$(-1)^{3+4+1}=1$. Extend any unit vector to a unitary basis and correct
the determinant on its last column. Congruence by this action preserves
unitarity and determinant since $\det(\bigwedge^2g)=(\det g)^4=1$.

For (116.10), a term with $2k$ distinct creators occurs with factor
$1/(2^k k!)$ times the signed sum over all their orders. This is the
ordinary Pfaffian of the indicated principal submatrix. Odd coefficients
vanish. In (116.11) the positive-spin compression is skew unitary at
each site, and the color change has determinant one even after repeating it
on both spin slots and all generations. Congruence thus preserves the unit
Pfaffian phase of the reference line. Nonvanishing on the *moving* occupied
line follows from [the compression bound in §117](frames.md#nonzero-occupied-vector-in-lemma-1172).
The adjoint calculation uses
[the full skew form and its minors](sources.md).

## From the occupied line to insertions

[The ordered identity](fock.md) starts with the positive spectral
projection. It gives the full source polynomial, including its value at
zero modes. The [adjoint proof in Lean](occupied.md) tracks the kernel,
the two seams and the color congruence through the ordered integral.
[The reflection calculation](reflection.md) checks both
crossings and the sign of the finite-time expression. It also gives
a two-background example in which dividing the Gram kernel by a
field-dependent scalar would require a separate proof.

For §118, check [the repair variables](repair-law.md), [the running
projection](running-band.md) and [the transfer of insertions](transfer.md)
separately. Each comparison records its own hypotheses.

## Scope of this check

Pages 927–928 choose a sufficiently large scale ratio $L$ divisible by 15
with $L=1\bmod16$, and impose minimum periods for repair and phase
comparisons. The article uses $L$ for the physical period, with a large
power of three $b$ as its block ratio. The deterministic map in Lean
has ratio three. Neither $b$ nor any string of ternary steps is divisible
by five. The article also uses independent Gaussian noise in its flow.
Composing deterministic maps alone gives neither the noise nor the
November hypotheses.
The [phase calculation](frames.md) stays within its admissible domain.
Extending the fields to bad regions and integrating the interacting
weights through all scales are separate problems. The continuum limit
and the supercharges remain open.

To check the manuscript identity in a checkout at the linked commit, run

```sh
git hash-object continuum-yang-mills-theory.pdf
shasum -a 256 continuum-yang-mills-theory.pdf
```

The Git blob is `693327be07b624cd7c98344da10f6c6bab533fbb` and the SHA-256
is `1b010c933d7fa42ac693b6f3fba27ff1a7b9e32564d811ba5f66e10c814fac24`.
