# From Euclidean reflection to the positive boundary form

The new input is [ReflectionPositive](ChargeLimit/ReflectionForm.lean) for
the ordered table $D$. Each test word has compactly supported letters in
strictly decreasing negative time bands. Evaluate a pair by reflecting
the first word, reversing its order, conjugating its tests and multiplying
by the article's conjugation matrix at each step. Divide each resulting
ordered reading by [factor](ChargeLimit/PointRead.lean) for its **resulting**
label list. Require nonnegativity of the resulting complex quadratic form
for every finite family with arbitrary complex coefficients. This includes
the empty word and mixed lengths. A diagonal inequality alone is insufficient.

[ReflectionPositive.boundary](ChargeLimit/BoundaryPositivity.lean) proves

$$
 \operatorname{Envelope}(D)\ \land\ \operatorname{ReflectionPositive}(D)
 \quad\Longrightarrow\quad
 \operatorname{Positive}(\operatorname{entry}(D.\mathrm{moment})).
$$

The conclusion is on all Schwartz words and includes Hermiticity. The
only continuation estimate here is the [seminorm bound](RECONSTRUCTION.md).
There is no assumed Hilbert space, adjoint identity for a boundary operator,
regularity axiom, or separately postulated positivity of a continued kernel.

## Why the two-variable continuation is positive

Use real nodes $s_n=1/(n+2)$ in the unit disk. For a continuous, separately
holomorphic kernel $H(v,w)$, suppose

$$
 \sum_{m,n}\overline{b_m} b_n H(s_m,s_n)\ \geq\ 0
$$

for every finitely supported complex family. Then $H(\bar z,z)\geq 0$
throughout the disk. Here are details of the Lean argument.

* On a circle of radius $\max(1/2,|z|)<r<1$, work in the sup norm on
  continuous functions. The Cauchy weights $(\zeta-w)^{-1}$ depend
  holomorphically on $w$ in the interior. Hahn–Banach and the identity
  theorem put the weight at $z$ in the [closed linear span](ChargeLimit/DiskWeights.lean)
  of the weights at the nodes.
* Use the same finite formulas on both sides with conjugate coefficients.
  [RimSamples](ChargeLimit/RimSamples.lean) bounds the errors of Cauchy
  integration in terms of the sup norms of these combined weights.
  [AnalyticKernel.estimate](ChargeLimit/PositiveKernel.lean) applies the
  argument twice, with a bound on the closed bidisk. This avoids any
  boundedness assumption on the sums of absolute values of the coefficients.
  The nonnegative sample forms converge to $H(\bar z,z)$.

## A single matrix, including unequal word lengths

Fix a finite family of compact words and $R\geq0$ bounding the norms of all
points of their individual supports. At height $\varepsilon>0$, use
$c=\varepsilon/((2R+1)2\pi)$ and the [disk chart](ChargeLimit/StripRead.lean)
$\chi_c$. For a pair with $p$ letters on the left and total length $k$,
the complex time at slot $j$ (starting at zero) is

$$
 \begin{cases}
  -\chi_c(v)x_{j3}-i\varepsilon(k-j) & j<p,\\
  \phantom{-}\chi_c(w)x_{j3}-i\varepsilon(k-j) & j\geq p.
 \end{cases}
$$

Spatial coordinates stay fixed. Each perturbation of the imaginary time
has modulus strictly below $\varepsilon/2$, so every strict tube inequality
holds on the support. [DoubleDeform](ChargeLimit/DoubleDeform.lean) proves
joint continuity and separate holomorphy of the integrals. At the conjugate
endpoints the chart takes values $-1,1$, giving the **exact** `Paper.shifted`
on both halves.

At real sample points, $\chi_c(s_n)=i r_n$ with $r_n\ne0$. Subtract a
common Euclidean time $\varepsilon(k-p+1/2)$ to center the slots. The
[total frequency identity](ChargeLimit/TubeStationary.lean) justifies this
even when the displacement depends on both word lengths. Each right
letter at index $i$ now has time $-\varepsilon(i+1/2)-r_n x_3$. Its
support lies in $(-\varepsilon(i+1),-\varepsilon i)$. The left letters
are precisely the reflections in reverse order, with the sample index
from the left. [AffinePacket](ChargeLimit/AffinePacket.lean) proves the
joint change of variables with the full inverse Jacobian. The
[slot recursion](ChargeLimit/ReflectionWords.lean) and
[kernel identity](ChargeLimit/ReflectedKernel.lean) retain all matrix
coefficients and phases.

The deformed quadratic form is one kernel $H$. Its sample form is the
Euclidean form on the Cartesian product of node indices and word indices,
with coefficients $b_m a_i$. Thus the two-variable lemma applies. First
pass to the conjugate endpoints at fixed height, then let the height tend
to zero. [ReflectionMatrix](ChargeLimit/ReflectionMatrix.lean) proves the
compact-word result. Simultaneous cutoffs converge by joint sequential
continuity in finitely many slots. Four polarizations of the complex
inequality give Hermiticity.

## The spectrum condition in the same conventions

[LocalMoments.spectral_iff](ChargeLimit/ConeConverse.lean) identifies the
suffix multiplier tests with the numerical energy condition under the local
field axioms and invariance. The reverse direction uses the actual target
spectrum test. [FrequencyConverse](ChargeLimit/FrequencyConverse.lean)
converts radians to cycles with the metric signs, translates any suffix
and integrates its modulations against an outside test. The multiplier
restriction gives zero. The adjoint recursion gives zero against every
word bra and cyclicity gives the operator conclusion. In particular,
`Envelope.spectral` needs no extra energy inequality once the remaining
local field axioms and invariance have been established.

These results do not establish reflection positivity for the signed
overlap lattice action. The finite cutoff, the four antiperiodic seams
and the continuum limit are distinct issues. The theorem concerns the
ordered limit and does not impose reflection positivity at every cutoff.
