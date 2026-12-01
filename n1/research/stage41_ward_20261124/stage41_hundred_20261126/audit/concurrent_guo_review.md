# Concurrent Guo update: independent review and coverage effect

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/repo_audit`, for Li Botao.
26 November 2026 UTC. Internal AI review with exact source and fixture
replay; no external human refereeing or formal verification is claimed.

## Exact snapshot and decision

During the continuation, Guo Shaoyang's PR163 advanced from
`6a83c0ae51bc764084a36d3e99eaeb08378e8759` to
`eb8655d04b08774af1b821c6e361fc0df7cdf431`.

**Accept the two new results at their stated fixed-period scopes.**
The new [global tree/Haar upper bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/eb8655d04b08774af1b821c6e361fc0df7cdf431/n1/research/shaoyang-verified-evidence-20261126/B08/ward_global_tree_haar_upper.md)
controls the actual entire complement of the sixteen central rooted
charts. Together with the [six-channel curvature envelope](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/eb8655d04b08774af1b821c6e361fc0df7cdf431/n1/research/shaoyang-verified-evidence-20261126/B08/ward_six_channel_curvature_power.md),
it supplies an explicit unnormalized complement bound for all six
original bare Ward channels at \(N=42\), including their fixed finite
mass derivatives.

A separate normal-coordinate atlas over the regular flats is no longer
a necessary method for obtaining this complement upper bound. The earlier
planning language must permit this equivalent global estimate. The new
proofs do not quantify the central longest-row annulus comparison or its
cone-core error, evaluate an actual positive-coupling Ward integral, or
construct a coupled critical trajectory.

## Global tree/Haar estimate

The source notation is retained. \(V=N^4\), \(M=3V-3\) is the number of
ordinary non-tree links after extracting the four root-axis seam
holonomies, and \(P=3N(N-1)\) is the maximum comparison-word area.
For the original action, quaternion chord and fundamental operator
distance agree, and

\[
S_W=2\sum_p d(U_p,I)^2,\qquad
L_W=\frac{MP+6N^2}{2}.
\]

The individual rooted words use distinct plaquettes. Their squared errors
are therefore bounded by the word length times the sum of squared
plaquette errors. Summing over different words may reuse plaquettes, but
the source pays the complete \(M P\) factor and does not claim distinctness
across different words. The six cycle commutators contribute \(6N^2\).
Thus the displayed global inequality \(E\le L_W S_W\) has the correct
normalization and count.

Tree gauge fixing factors the \(V-1\) site-gauge Haar probabilities out
exactly and leaves independent normalized Haar measures on \(3V+1\)
links. Conditional on the four holonomies, each ordinary-link Gaussian
integral is independent of its reference by Haar invariance. Its radial
density and upper bound are

\[
\frac{2}{\pi}r^2\sqrt{1-r^2/4}\,dr,\qquad
\int e^{-t d(U,R)^2}\,dU
\le \frac{1}{2\sqrt{\pi}}t^{-3/2}.
\]

The source defines \(A=1/(2\sqrt{\pi})\).
For a selected largest holonomy imaginary vector, each other holonomy's
two perpendicular coordinates have the uniform unit-disk marginal.
The retained commutator is exactly four times the squared cross product.
Consequently the three conditional disk integrals give
\((4t|v_i|^2)^{-3}\). Summing four choices of the selected largest row
and using \(|v_i|>\eta\) gives
\(t^{-3}/(16\eta^6)\), with no omitted Haar factor.

The actual-chart inclusion is also quantitative. At \(N=42\),
\(R_c=10^{-11}\), the whitened rooted-coordinate map has the source's
constant \(K=64673\), and

\[
3K^2R_c<\frac14.
\]

The logarithm map therefore covers the centered link-logarithm ball of
radius \(3R_c/4\) by the stated contraction argument. The choice

\[
\eta=\frac{R_c}{32N^2}
\]

makes the coordinate-small tree configuration lie strictly inside one
of the same sixteen open central saturations. This is a genuine inclusion
for arbitrary compact fields, not an assertion restricted to the flat
manifold.

On the remaining region with an ordinary-link error larger than \(\eta\),
half the ordinary Gaussian exponent gives
\(\exp[-t\eta^2/2]\). The other half integrates to
\(A^M2^{3M/2}t^{-3M/2}\). The elementary bound
\(x^3e^{-x}\le27\) supplies the exact factor \(216\eta^{-6}t^{-3}\).
Adding both regions proves

\[
\int_{\rm complement} e^{-\kappa S_W}\,dU
\le
A^M\eta^{-6}
\left(\frac1{16}+216\,2^{3M/2}\right)
\left(\frac{L_W}{\kappa}\right)^{(9V-3)/2}.
\]

At the actual period,

\[
V=3111696,\quad M=9335085,\quad P=5166,
\]
\[
L_W=24112529847,\qquad
\eta=\frac1{5644800000000000},\qquad
\frac{9V-3}{2}=\frac{28005261}{2}.
\]

In particular the complement has the exact factor \(g^{28005261}\)
when \(\kappa=g^{-2}\). The prefactor is explicit but depends extremely
strongly on the fixed period. No uniform physical-running bound follows.

## Six original channels and their curvature power

The clover coefficient normalization is correct:

\[
|2a|^2=4(1-a_0^2)\le2S_p,\qquad
\sum_A |F_A(x)|^2\le\frac12S_W.
\]

The four clover leaves per plane are distinct at the stated period.
The source row norm therefore costs at most
\(\sqrt{p/2}\sqrt{S_W}\), where the source's \(p\) is the number of
retained planes. The full skew cofactor has operator norm equal to the
product of all singular-value pairs except the smallest pair. Its
polynomial continuation retains physical kernels. Bounding the remaining
singular values by \(8+|m|\), the spin trace by four, and the complete
spatial sum by \(N^3\) gives the stated envelope

\[
|J_i|
\le
2\sqrt{p_{\rm sink}p_O}\,N^3 S_W
(8+|m|)^{6V-1}.
\]

The central difference has two absolute coefficients \(1/2\), so it pays
no additional factor two. There is no extra inverse power of the coupling
from that difference.

The pointwise inequality

\[
S_W e^{-S_W/g^2}
\le\frac{2g^2}{e}e^{-S_W/(2g^2)}
\]

combines with the global complement estimate at
\(\kappa=1/(2g^2)\). After the source's \(N^4/g^2\) or \(N^5/g^2\)
rescaling, all six still-unnormalized complement terms have the factor
\(g^{9V-3}\) with explicit constants. Dividing by the leading unlogged
power and \(\log(1/g)\) gives a complementary contribution to a future
\(1/\log(1/g)\) error budget. It does not supply the central comparison
error or a complete finite-coupling interval.

Mass derivatives retain the curvature factor: the original insertion rows
are mass independent, and the full cofactor is a polynomial in the mass.
A complex mass circle gives the claimed finite derivative majorant.
This statement does not cover differentiated physical coupling weights,
transported source dictionaries, or a cutoff-uniform source norm.

The Cartan spike family also checks. Its exact action and neutral-channel
coefficient are

\[
S_W=16N^3(1-\cos(\varepsilon/2)),\qquad
|J_{c_2,\chi^E}|=2P_0(U_\varepsilon)\sin^2(\varepsilon/2).
\]

Their ratio tends to \(P_0(U_0)/(4N^3)>0\). On this field only the electric
clover is nonzero, so the full probe agrees with its electric part. The
counterfamily rules out a stronger uniform pointwise curvature power;
it does not rule out integrated cancellations.

## Relation to the current continuation and checklist

There is concurrent overlap in the rooted comparison-word lemma,
including the maximum \(5166\) distinct plaquettes at period 42.
That shared intermediate calculation must not be presented as two
distinct breakthroughs.

The accepted outputs differ:

- Guo's direct Haar argument gives the global power bound on the actual
  central-chart complement, including noncentral flat neighborhoods.
- The continuation's separate geometric theorem gives a distance from an
  arbitrary field to the gauge orbit of the entire flat family, an
  explicit finite all-flat cover and its exponential off-flat tail.

The immutable version 1.0 baseline remains a historical 36-unit inventory
at its declared `6a83c0a` input. Its literal requirement for a regular
normal-coordinate atlas should be generalized in a separately retained
live version to the actual integrated complement/core estimate, attainable
by an atlas **or an equivalent global argument**. The same weights and
baseline tally can remain.

These new files supply the global complement part of B03c. Its central
cone-core and central comparison remainder are still unpaid. Under the
existing all-or-nothing leaf policy, B03c remains at zero. The already
reviewed geometric B03a increment therefore still gives

\[
36+1=37,\qquad100-37=63.
\]

This zero additional leaf increment is not a judgment that Guo's new
theorem is insubstantial. The checklist's combined supplier leaf is
coarser than this real completed substep. The live next-work statement
must now name the remaining central annulus/core estimates, not demand
the no-longer-necessary regular atlas.

The common-leading-vacuum Ward supplier should likewise be permitted
in the live description, with all four necessary \(\tau,s\) mass
derivatives included. Neither the common-factor cancellation nor the
present complement envelope provides the actual central integrated
errors needed for a named positive coupling.

## Independent fixture replay and exact source identities

Both finite fixtures were replayed successfully:

```sh
python -I -B ward_global_tree_haar_fixture.py
python -I -B extracted_six_channel_fixture.py
```

The second program was extracted verbatim from the source note's Python
block. Its output and the global-tree fixture output both match the
upstream log Git blobs exactly. Runtime: Python 3.12.14; SymPy 1.14.0
for the embedded spin check. No physical finite-coupling integral was
evaluated by either fixture.

| Pinned artifact | Git blob |
|---|---|
| Global tree/Haar proof | `70ad089942af7746b677bab0b7bc592a0190bcaa` |
| Six-channel curvature proof | `7e5c376c43e3d020db617ec4972e92dae4ec9684` |
| Tree/Haar fixture | `3428ce0c98de08aff4427698f5a1fbfff09ce29f` |
| Replayed tree/Haar output | `9b1815fc51563841bc37ccaa92d26d6e9639c33b` |
| Replayed curvature output | `c1baf0446c452b46b20cbb1d2cf6e3f586d981e2` |

The exact input copies, extracted program and replay logs are retained
in `concurrent_guo_sources/`. The machine-readable receipt,
including source SHA-256 values and the exact period constants, is
[concurrent_guo_verification.json](concurrent_guo_verification.json).

No unresolved mathematical defect was found in the bounded claims
reviewed here. Full B08 acceptance and the coupled interacting
trajectory remain open.

