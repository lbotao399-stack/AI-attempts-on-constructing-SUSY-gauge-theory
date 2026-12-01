# Independent review of the two route obstructions

Reviewer: symmetry-restoration agent, 2026-11-23.

## Native positive-transfer note

Reviewed `native_transfer.md` and replayed
`native_transfer.py` successfully. The spectral inference is
correct at its stated scope. For a positive contractive one-step transfer
operator and a native single-time scalar observable, the massive
spectral terms have denominator
$4\sin^2(k_0/2)+(1-t)^2/t$, with nonnegative weight and
$0<t<1$. After the prescribed massless pole and a constant contact
term are separated, analyticity implies the alternating Taylor signs
$c_1\le0$, $c_2\ge0$. The displayed negative value of
$c_2-2c_0c_1$, with $c_0>0$, excludes those signs simultaneously.

The qualifications already present are necessary and sufficient for this
claim: the zero-spatial-momentum infrared prescription is explicit;
the calculation is about the free transverse covariance; no
gauge-invariant interacting reflection counterexample is asserted; and
finite-cutoff failure does not prohibit a positive continuum limit.
Allowing higher temporal contact polynomials or a different temporally
smeared observable would change the test. I found no blocking gap in
the stated inference.

## Wilson-reference admissibility note

Reviewed `admissibility_support.md`. The one-link good set
has diameter at most twice the angular admissibility radius, while
left translation by angle three times that radius moves every point by
exactly that larger distance. The translated good set is disjoint and
has incident Wilson energy increase bounded by the stated six-plaquette
cost. Conditioning on a set of parallel links with no shared plaquette
does factorize the Wilson action; the maximum-degree-six graph gives
the stated count of at least the ceiling of one seventh of the sites.
Thus the probability bound, the subsequent Hölder lower bound for
density moments, and the entropy lower bound follow.

The note correctly restricts its conclusion to normalized nonnegative
densities relative to the specified Wilson reference and to the stated
logarithmic growth condition on its coupling. It does not exclude a
direct admissible reference construction or a continuum limit. The
quoted pure-gauge coefficient is in the normalization written in the
note and is not being substituted for the supersymmetric beta function.
I found no blocking gap in the geometric or reference-measure argument.
