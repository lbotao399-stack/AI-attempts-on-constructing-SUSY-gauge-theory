# Independent AI review of the complete curved grouped fermion mean

24 November 2026, Pacific date. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, source subagent /root/quartic.
Author reviewed: GPT-6 Astra Pro, coordinating agent.
Parent: Issue 72. This is an AI review, not external human refereeing.

Reviewed in full:
[curved_grouped_fermion_mean.md](../curved_grouped_fermion_mean.md),
including its actual-history definition, complex coefficient norm,
all support and constant estimates, and final scope.
The inherited complete free mean and the independently checked
[grouped covariance calculation](grouped_covariance_and_original_sources.md)
were checked against the conventions used here.

## 1. Complete matrix and history

The composed contact is exactly \((1-L^{-1})C^{-1}/2\).
Consequently the lift and mean coefficients in (2) are
\(2/(L-1)\) and \(2\sqrt L/(L-1)\). The full matrix uses the
actual product of the intermediate coisometries. It does not identify
that product with a first-level forest. The original covariant
twenty-four-path Dirac operator, its exact opposing stabilizer,
the conditional Pfaffian and both source polynomials remain.

The smallness assumptions concern complete fundamental plaquette and
interlevel chords. They allow arbitrary global holonomies. The paths
and every cancellation are first specified on the integer cover,
then periodized with the original temporal signs.

## 2. Complex inverse and complete path moments

For the cell Bloch kernel, the displacement relation gives
\(|n|_1\le |r|_1/L+4\). The original coefficient bound
\(4e^{-\sigma |r|_1}\), together with
\(e^{4|v|_\infty}<2\), proves the factor eight in (6).
Both matrix row and column estimates hold. At the chosen \(s_L\),
the inverse perturbation is at most \(1/4\), so the inverse bound
\(2B_L\) and the contour-shift coefficient estimate (7) are valid
for the whole cell matrix. Physical zero aliases cause no singularity
in this matrix.

The inverse path sums contain exactly the necessary \(L^4\)
internal-column multiplicity. The length bound
\(L(|n|_1+4)\) gives the displayed moments \(R_0,R_1,R_2\).
The rectangular mean has one coarse endpoint, so its fine-row
sum has no such multiplicity. Its moments \(M_0,M_1,M_2\)
correctly inherit the complete free mean's \(L^{-3/2}\) factor.
The extra endpoint weights are paid by the stated \(4/3\) and
factor-two reserves. For the Dirac moments, the unused decay between
\(\sigma\) and \(\sigma/2\) also pays a singleton endpoint:
\(a_L\le \sigma/2^{17}\), while the change of the positive lattice
sums over that interval is larger than this factor.

The original canonical mean estimate is strictly less than \(3/128\).
Multiplication by \(4/3\) therefore gives (9), strictly less than
\(1/32\). The full spinor-color block to scalar-row conversion
factor twelve is conservative and retains every coordinate.

## 3. Exact errors, their supports and constants

The complete adjoint chord estimate (12) is correct:
its constant coefficient costs \(2\varepsilon\), all higher Taylor
coefficients cost at most \(e^{12\rho}-1\), and
\(\rho\le\varepsilon/12\) gives the bound \(4\varepsilon\).
The infinite Taylor sum is retained.

For a concatenated pair of coordinate paths, the closed word has
length at most \(2(\ell_1+\ell_2)\). Its sorting uses at most
\(2(\ell_1+\ell_2)^2\) plaquettes. The exact complete-suffix
identity cited in the proof makes every coefficient word linear
in the boundary length. It does not introduce an exponential
of the filling area. The bound \(32(\ell_1+\ell_2)\) dominates
the full connected support of each marked term.

Thus the two support weights and every unmarked Taylor coefficient
are paid by the reserve
\[
161a_L\le \frac{s_L}{256L}.
\]
The plaquette count, the \(4\varepsilon\) chord bound and the stated
factor-two reserve give exactly the constant sixteen in (13).
The convolution is carried out with all scalar free coefficients
before a vanishing free entry is canceled. Nonzero cover windings
are never filled by plaquettes.

Unfolding a level-\(t\) edge gives
\[
e_t\le (3^t-1)\varepsilon/2.
\]
Summing all eight-edge forest paths gives total fine length at most
\(4(L-1)\) and fundamental transport error at most
\(2L\varepsilon\). A pair of paths and its direct endpoint path
has length at most \(12L\), with at most \(72L^2\) sorting
plaquettes. These counts, including complete intermediate supports,
are bounded by both constants in (15). The first row bound retains
its exact \(L^{-2}\) entry coefficient; the second retains all
\(L^4\) entries of coefficient \(L^{-4}\).

The comparison of the twenty-four-path average with the single
coordinate-path auxiliary matrix gives
\(64\varepsilon S_2(e^{-\sigma/2})\). Hence the coefficient
norms \(E_A,E_R,E_M\) in (16)--(17) bound the actual residuals,
with the displayed order of multiplication.

## 4. Exact inverse, mean and Gaussian radius

The complete residual satisfies \(\varepsilon E_R\le1/4\).
The full Neumann series therefore converges in the declared
support/Taylor matrix norm and proves (19). It keeps all terms of
the actual inverse. The reverse product has the same estimate
on the cover; finite-torus inversion also follows directly.

The ordered residual identity for the mean is exact. Using (19)
and the last threshold in (18) gives
\[
24R_0 E_M\varepsilon\le\frac1{64},\qquad
\|\mathcal M\|_{\mathrm{canonical\ row}}
<\frac1{32}+\frac1{64}=\frac3{64}<\frac1{16}.
\]
The distinction from an operator-norm contraction is necessary
and is correctly stated.

For a real history, Schur's estimate bounds the full covariance
operator by \(2R_0\), so the complete Pfaffian Gram cost is
\(\sqrt{2R_0}\). The source-row assumption in section 6 gives
translation cost at most \(1/2\). With the stated common radius,
\[
\frac h{16}+\sqrt{2R_0}+\frac12=\frac9{16}h<h.
\]
The all-degree Gaussian substitution follows from the full
Pfaffian bound; no separate absolute sum over Wick pairings is
needed. The complete external source quadratic polynomial and
conditional scalar factors remain outside this substitution.

## 5. Acceptance and remaining scope

The theorem is accepted as a uniform-in-depth and uniform-in-volume
conditional reference result on its explicit complete-history domain.
It proves a connected coefficient expansion of the actual inverse
and mean, with fixed positive radii and spatial exponent once \(L\)
is fixed. It supplies a fixed fermion radius for all interaction
degrees under the stated real-history source-row condition.

It does not prove that actual interacting histories belong to that
domain, the source-weighted cost of its compact complement, the
complete grouped scalar output, a tuned mass trajectory, or the
physical original composite-source dictionary. These are correctly
left explicit. In particular the conditional Gaussian theorem alone
closes none of C14, C15 or B08.
