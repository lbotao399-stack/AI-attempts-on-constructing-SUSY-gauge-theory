# The two chiral contact matrices

[Guide](README.md) · [Haar reduction](REDUCTION.md) · [Contact algebra](CONTACTS.md) · [Subtractions](SUBTRACTION.md) · [Audit](VERIFY.md)

Fix an admissible cutoff and a scaling sequence with the mod-four
index property at every period. Keep its couplings, periods,
spacings and vacuum denominator. In each of the two Weyl sectors
select the twelve labels $F_{ik}\lambda_\alpha$ with $i<k$ and
$\alpha$ in that sector.

**Exact range.** Allow a complex matrix of coefficients among the
twelve labels of each sector, depending on the regulator. Keep all
other output rows fixed. The two same-chirality pair tables have
precisely the following simultaneous finite limits on joint tests.

\[
 D^s_{ij}(f)=W^s_{ij}\int_{\mathbb R^4}f(y,y)\,dy,\qquad
 (W^s)^T=-W^s,\qquad s\in\{+,-\}.
\]

Every pair of complex alternating $12\times12$ matrices occurs.
Convergence on each joint Schwartz function already gives convergence
on bounded sets of joint Schwartz functions. The two tables vanish on
strictly time-ordered tests at **every** cutoff. The completed
two-letter observables of [the auxiliary construction](CONTACTS.md)
vanish on arbitrary tests.

The precise statements are
[`prescribed`, `Achieves.samples` and `Achieves.ordered_zero`](ChargeLimit/PlaquetteTrajectory.lean)
and [`exact_range` and `pointwise_range`](ChargeLimit/PlaquetteRange.lean)
in `ChargeLimit.Plaquette`. The pointwise version does not posit
linearity or continuity of the limit. Protected scaling sequences
exist by [`Finite.protected_sequence`](ChargeLimit/AxialPeriod.lean).

These quantifiers concern the two specified pair tables. The construction
can change mixed-chirality pairs and higher correlations. It gives no
common physical normalization satisfying the remaining target conditions.
In particular it does not prove that two solutions of the full construction
problem can have different contact terms.

## Why six independent directions survive

Use the [exact marginal](REDUCTION.md) on coarse links and all
canonically oriented forward plaquettes. Write $p=(x,i,k)$ with $i<k$,
$P_p$ for its retained plaquette and

\[
 f_b(P_p)=\mathrm{tr}(\sigma_b P_p)/(2\mathrm i),\qquad
 G_{pq}=\mathbf 1_{x_p=x_q}\,
  \mathbb E_{\rm vac}\sum_{b=0}^2 f_b(P_p) f_b(P_q).
\]

The expectation uses the normalized nonnegative vacuum density. The
three components are real by
[`component_formula`](ChargeLimit/PlaquetteCoordinates.lean).
For every real array $v$, the
[quadratic form](ChargeLimit/PlaquetteGram.lean) is

\[
 v^T G v=\mathbb E_{\rm vac}
    \sum_{x,b}\left(\sum_{p:x_p=x}v_p f_b(P_p)\right)^2 .
\]

Take $p$ with $v_p\ne0$. At the free coarse background keep every
other retained plaquette equal to one and move $P_p$ along a small
Pauli arc. One term in the sum becomes $v_p^2\sin^2 t$. The
[one-coordinate witness](ChargeLimit/PlaquetteWitness.lean) occurs
arbitrarily near the identity where the continuous vacuum weight is
positive. Full support of the reference Haar measure makes the
integral strictly positive. Independence under the weighted law is
unnecessary.

Thus $G$ has [positive determinant and rank $6N^4$](ChargeLimit/PlaquettePositive.lean)
at every positive integer period and real coupling. All entries have
absolute value at most $10^{-6}$, and
$G_{pq}^2<G_{pp}G_{qq}$ for distinct indices by
[the two-by-two minor test](ChargeLimit/PlaquetteBounds.lean).
These statements do not require a mod-four window. The
[joint thermal estimate](CHIRALSCALE.md) gives a volume-uniform
lower bound on the smallest eigenvalue of $\beta G$ for large
$\beta$ with bounded $\log\beta/N^4$ and $N\ge2$.

## The sign and the number of powers of the spacing

On the index window the [fixed-field contraction](ChargeLimit/PlaquetteContract.lean)
reduces the ordered two-letter Berezin numerator to the vacuum
numerator times the color contraction and $-C_{\gamma\alpha}$ for
spins in the same Weyl sector. The calculation allows zero modes.
After integration and normalization the two-point matrix in either
sector is

\[
 G\otimes J_s,\qquad
 J_+=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad J_-=-J_+.
\]

Here the order inside each Weyl pair is $(0,1)$ or $(2,3)$. Each
[alternating matrix](ChargeLimit/PlaquetteChiral.lean) has determinant
$(\det G)^2$ and rank $12N^4$. The coincident signs of the antiperiodic
translations cancel on all four axes by
[`constant`](ChargeLimit/PlaquetteTranslate.lean), using the
[pinned finite translations](DIAGONAL.md).
Each site therefore carries the same six-by-six block $H$ of $G$.

For any two output rows supported on strengths of one chirality,
collapse opposite orientations by taking their coefficient difference.
Equal directions contribute zero on every configuration. Let $T$ be
the resulting matrix with twelve columns. For all joint Schwartz tests,

\[
 \mathcal C_{ij}(f)=A_{ij}\,a^4\sum_x f(p_x,p_x),\qquad
 A=a^4\,T(H\otimes J_s)T^T .
\]

The two powers $a^4$ account for the original $a^8$ in the ordered
pair sum. The transpose keeps complex bilinearity. See the
[orientation reduction](ChargeLimit/PlaquetteRows.lean),
[absolute integrability of finite sums](ChargeLimit/PlaquetteLinear.lean),
[formula](ChargeLimit/PlaquetteMixed.lean) and
[determinant criterion](ChargeLimit/PlaquetteCongruence.lean).
The same compact [probe](ChargeLimit/PlaquetteProbe.lean) recovers
every entry by a scalar division for every $a>0$.

## Realizing a prescribed table

The [two-row elimination](ChargeLimit/SkewPivot.lean) and
[finite induction](ChargeLimit/SkewDecompose.lean) write any complex
alternating matrix of order at most twelve as $UV^T-VU^T$ with six
columns for each factor. Singular matrices are included. The first
spin can carry $UH^{-1}$ and the second $\pm V$. The sign cancels
the sign of $J_s$. To prescribe $A$ apply the construction to
$a^{-4}A$. See [`synthesize_scaled`](ChargeLimit/PlaquetteSynthesis.lean).
The inverse used here can grow along the sequence.

[`program_iff`](ChargeLimit/PlaquetteProgram.lean) installs both
prescriptions in one `Paper.Field` matrix. They can be chosen
independently at each cutoff. `program_else` and `program_graded`
verify the unchanged rows and parity. For any prescribed limit $W$
use its constant sequence of amplitudes. Conversely, the
[strong classification](ChargeLimit/PlaquetteClassification.lean)
forces convergence of the amplitudes and alternation passes to the
limit. For a matrix subtraction $B_n\Delta$, the same classification
requires the two [polynomial bounds](SUBTRACTION.md) on each entry of
$B_n$ and entrywise convergence of $A_n-B_n$. The latter limit gives
the coefficient of the remaining diagonal distribution.
