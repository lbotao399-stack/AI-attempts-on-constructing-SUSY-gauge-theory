# Resolving the signed lattice index

[Guide](README.md) · [Contact terms](CONTACTS.md) · [Opposite pair](NEUTRAL.md) · [Positivity and selection](SELECTION.md) · [Audit](VERIFY.md)

Use $Q(U)$ for the article's complex-valued `latticeIndex` with
the cut at `opposite N`. Write $E_f$ for the ordinary signed
reading with an extra factor $f(Q(U))$ in the **numerator**. Retain
the full vacuum integral in the denominator. An index sector here
is a restriction on a gauge integral at a fixed regulator. The
vacuum sectors in the [construction](CONSTRUCTION.md) instead
refer to the decomposition of the limiting physical state.

For $k$ insertions put $J_k=\mathbb Z\cap[-2k,2k]$ and
$E_j=E_{\mathbf 1_{\{j\}}}$. For the original product of the
mixed lattice fields, at any sites including coincidences,

\[
 E_f=\sum_{j\in J_k} f(j)E_j.
\]

This equality also holds after the original position sum, with
its factor $a^{4k}$ and an arbitrary joint test. The proof allows
**every** function $f:\mathbb C\to\mathbb C$. Even if $f$ is not
measurable, the weighted density is integrable. See
[measured_integrable](ChargeLimit/SectorObservable.lean),
[resolution](ChargeLimit/SectorResolution.lean) and
[observed_sum](ChargeLimit/SectorLimits.lean). The cutoff is an
article `IsCutoff`. For $f=1$ this is literally
[`Paper.latticeCorrelation`](ChargeLimit/SectorSamples.lean).
The vacuum numerator is $f(0)$ times the original denominator.
In particular $f(z)=e^{it z}$ leaves the vacuum integral unchanged
for every real $t$ [by the vacuum identity](ChargeLimit/SectorTheta.lean).
Dividing by the vacuum integral restricted to a nonzero index
would give a zero denominator.

## Why the support is finite

1. For a fixed regular fiber, conjugate the spin rotation by
   the local contraction $W$ to obtain
   $A_t=W\,\mathrm{subst}(R_t)\,W^{-1}$. The exact
   [reading identity](ChargeLimit/SectorAction.lean) gives
   $\mathrm{read}(A_t X)=e^{itQ}\mathrm{read}(X)$ for all $X$.
   The action composes additively and respects the product
   `Contact.join 1`.
2. A raw homogeneous insertion of charge $q$ becomes an
   eigenvector after $W$. A nonzero reading gives
   $e^{itQ}=e^{itq}$ for every real $t$. Differentiating at zero
   [identifies the two complex numbers](ChargeLimit/SectorPhase.lean).
   This step uses no integrality assumption on the trace.
3. The [degree filtration](ChargeLimit/SectorDegree.lean) is
   stable under both $W$ and $W^{-1}$. A linear functional
   nonzero on a polynomial of degree at most $d$ detects a
   homogeneous summand with $|q|\le d$.
   [Degree.index_bound](ChargeLimit/SectorDetect.lean) applies
   this to $W^{-1}X$ and the reading after $W$.
   [Degree.literal](ChargeLimit/SectorLiteral.lean) counts
   the actual factors including the bilinear constant. This gives
   $d=2k$ even for arbitrary mixing.
4. The Wilson weight localizes nonzero densities to regular
   fibers. Thus only $J_k$ is seen. On the filtered space, the
   [Fourier projectors](ChargeLimit/SectorProjector.lean) define
   $f\mapsto\sum_j f(j)P_j$. This map takes $1$ to the identity
   and products to [composition](ChargeLimit/SectorCalculus.lean).
   Applied to the literal product it gives a smooth insertion
   realizing $E_f$ in the [ordinary integral](ChargeLimit/SectorMeasure.lean).

If the mixing is graded, $d$ sharpens to the number of strengths
plus twice the number of bilinears. On `Finite.IndexWindow N c`
the possible indices are divisible by four as well. Hence
$d<4$ implies $E_f=f(0)E_{\mathrm{const}\,1}$. In particular this holds for every pair
containing a strength, even at the same site. See
[sharp_support](ChargeLimit/SectorWeight.lean) and
[strength_pair](ChargeLimit/SectorLow.lean).
There is a [single admissible cutoff](ChargeLimit/AxialWindow.lean)
and a fixed $B\ge1$ giving this window for **every** $N=2MB$
with $M\ge1$, at every coupling.

## Sampling actual ordered correlations

The charges of the raw bilinears with Boolean labels true and
false are $2,-2$. The strengths have charge $1$ for spin
indices $0,1$ and $-1$ for $2,3$. Let $q(m)=\sum_i q(m_i)$
for a word of input labels. For the simultaneous contraction
of the raw product, arbitrary mixing $Z$ and output labels $l$,
the [exact expansion](ChargeLimit/SectorSource.lean) reads

\[
 E_f^{Z}(l)=\sum_m f(q(m))\Big(\prod_i Z_{l_i m_i}\Big)
                   E_{\mathrm{const}\,1}^{I}(m).
\]

Grassmann factors stay in their original order.
With $f(z)=e^{it z}$ the effect is a twist of the **columns**
of $Z$ by $e^{itq(m_i)}$. For strictly time-ordered tests all
nonzero samples have distinct sites. Here the simultaneous and
literal products agree and the twisted values $F(t)$ are exactly
the [original target readings](ChargeLimit/SectorCorrelation.lean)
with the twisted matrix. At a coincidence the literal formula
uses $A_t$ on the whole product. Simply twisting the columns
there misses the contact correction.

For $D=4k+1$ take $t_n=2\pi n/D$, $0\le n<D$. Then

\[
 E_j=D^{-1}\sum_{n=0}^{D-1}e^{-it_nj}F(t_n)\qquad (j\in J_k).
\]

See [ordered_recover](ChargeLimit/SectorRecover.lean) and
[literal_recover](ChargeLimit/SectorSamples.lean). On the index
window keep only $4\mid j$ and use
$D=2\lfloor k/2\rfloor+1\le k+1$, $t_n=2\pi n/(4D)$.
[Short recovery](ChargeLimit/SectorShort.lean) includes $k=0$.

Fix the regulator sequence, output labels and one time-ordered
Schwartz test. Under `L.Scaling`, the following are equivalent.

* The $D=4k+1$ ordinary twisted readings are Cauchy.
* $E_f$ is Cauchy for every fixed $f$.
* Under `Finite.Protected L` one can instead test just the
  shorter list above.

[criterion](ChargeLimit/SectorCriterion.lean) and
[compressed](ChargeLimit/SectorCompressed.lean) prove both
directions. The resulting convergence is [uniform](ChargeLimit/SectorUniform.lean)
over $|f(j)|\le B$ on $J_k$, with no bounds elsewhere.
Every fixed order of differentiation of the real angle response
converges uniformly on **all of** $\mathbb R$ to the corresponding
derivative of the finite limiting series.
At zero, order $d$ inserts $(iQ)^d$ in the numerator.
The [finite series proof](ChargeLimit/SectorJets.lean) avoids
differentiating a gauge integral. The zero-angle moment identity
also holds for the contact-corrected action on arbitrary tests.

## Using only the untwisted table

Here is a sufficient condition involving one matrix per regulator.
Suppose $CZ=Z\,\mathrm{diag}(q)$ at a given regulator. Define

\[
 (G_C v)(l)=\sum_i\sum_b C_{l_i b}\,v(l[i\leftarrow b]).
\]

For each input $m$ the column $l\mapsto\prod_i Z_{l_i m_i}$
satisfies the [eigenvalue identity](ChargeLimit/SectorGenerator.lean)
with eigenvalue $q(m)$. On the span of these columns
[finite interpolation](ChargeLimit/SectorInterpolation.lean)
gives, for the ordinary ordered table $v$ at this regulator,

\[
 E_j=\prod_{\substack{r\in J_k\\r\ne j}}
           \frac{G_C-rI}{j-r}\,v,\qquad
 G_C E_f = E_{z\mapsto zf(z)} .
\]

[Both equations](ChargeLimit/SectorMatrix.lean) hold without
inverting $Z$ or requiring diagonalizability outside this span.

Suppose `L.Converges` holds for the ordinary table and there
are matrices $C_n$ implementing this identity for all sufficiently
late $Z_n$, with $C_n\to C$ entrywise. This is the separate
[`Stable L C`](ChargeLimit/SectorContinuous.lean) hypothesis.
All the sampling conditions then follow and the interpolation
formula applies directly to the ordinary limiting table with $C$.
The outputs [agree with the sample limits](ChargeLimit/SectorStable.lean)
for every such choice. They [sum to the original table](ChargeLimit/SectorSpectrum.lean)
and satisfy $G_C E_j=j E_j$. In particular, if $Z_n$ eventually
mixes only equal charges, there is a single surviving index per
ordered word and $E_f(l)=f(q(l))v(l)$
[at the limit](ChargeLimit/SectorPure.lean).

The construction requires graded mixing. Grading alone gives
no identification of opposite chiralities, so the extra matrix
condition has been kept explicit. These implications do not
establish ordinary convergence for the physical sequence,
a positive decomposition by index, or the supersymmetry Ward laws.
