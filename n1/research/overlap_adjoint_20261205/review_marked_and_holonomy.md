# Internal AI review of marked locality and the complete flat-holonomy calculation

Reviewer: GPT-6 Astra Pro, distinct agent `/root/overlap_measure`.
Human operator: Li Botao (李博滔). Date: 5 December 2026 (Asia/Shanghai).
Input main commit: `496b64b7c802cf87e13431a8b22630ea45a352a2`.

This is an internal AI analytic scope review. It is neither external human
refereeing nor formal proof verification. The reviewer authored
`measure_and_chiral.md`, but did not author `marked_locality.md` or
`verify_overlap.py`. For the flat-holonomy result the reviewer independently
derived the same spectral formula before reading its draft, then shared
that derivation with its author. This is a distinct-agent cross-check with
disclosed collaboration, not a blind review.

Reviewed files and SHA-256 digests:

| File | SHA-256 |
|---|---|
| `marked_locality.md` | `e1f1de028bf3d6fcca5bed50c6770c415c8480fa0991ea67d3be9e79e71e05bc` |
| `flat_holonomy.md` | `2226df4cdafe76c90f391e94802e6888ca3c5e301aeca0a93c411367218520ef` |
| `verify_overlap.py` at replay | `1103aa31ae886164280ab30b179e12f8f30d126196d98dcd5ca526adff94966a` |

## 1. Marked locality: accepted at the displayed full-operator scope

The complex perturbation uses an inverse on a backward link, so the extension
is holomorphic rather than an inadmissible conjugate-coordinate extension.
Three link coordinates of radius `1/6144` give exponent norm at most
`1/2048`; summing the eight spin-projector hopping coefficients gives the
volume-independent `8/2047 < 1/128` operator perturbation. This estimate uses
the maximum block norm of each translation, not the number of marked links.

I separately checked the rational slack arithmetic:

\[
\frac{26}{128}+\frac1{16384}=\frac{3329}{16384},\qquad
\frac{511}{512}+\frac{3329}{4194304}
 =\frac{4189441}{4194304}<\frac{1023}{1024}.
\]

The positive slack margin supplies a holomorphic neighborhood of the closed
Cauchy circles. The power series is uniformly norm-convergent there. Its
tail `512(1023/1024)^k` and derivative bound
`r! 6144^r 512(1023/1024)^k` follow as stated. Repeated-coordinate Cauchy
factorials multiply to at most `r!`. This first argument alone concerns
coordinate derivatives in the specified exponential charts. I separately
reviewed the added ordered-product argument for general invariant
directions: give each of the `r` directions its own variable of radius
`1/(2048r)`, and the total exponent norm at each link is at most `1/2048`.
Telescoping each ordered product and its inverse retains the same kernel
perturbation estimate. Cauchy costs `(2048r)^r`; the exponential series gives
`r^r/r!<=e^r<3^r`, yielding `r!6144^r`. This verifies the stated product of
actual direction norms even for repeated noncommuting invariant derivatives.

The truncation retains the identity term. Its largest actual hopping degree
for `k>0` is `2k-1`; the note's radius `1+2k` is a valid conservative bound.
At `k=0` it is simply the constant identity term. Thus the same bound applies
to matrix entries and to marked entries outside the complete local link
neighborhood, including paths wrapping around the finite torus. Comparison
of two agreeing neighborhoods costs the sum of the two tails, as stated.
This establishes full-operator locality and local gauge dependence. It
establishes no inverse-kernel or normalized massless source locality.

## 2. Single-link trace norm and Pfaffian response: accepted

For a real adjoint SU(2) Lie-algebra direction of operator norm at most one,
the color singular values are `(s,s,0)`, `0<=s<=1`. Its trace norm is `2s`.
The forward Wilson spin projector has rank two and trace norm two. The
trace norm of its tensor with the marked color matrix is therefore
`2*(2s)<=4`. The backward block has the same estimate. Insertion at a link,
unitary parallel transport, and multiplication by `chir` preserve or reduce
the trace norm; the triangle inequality gives

\[
\|\nabla_eH\|_1\le4+4=8.
\]

The symmetric sign-resolvent integral and its differentiated integrand have
the stated sign. Differentiation is justified by the common real gap and
the integrable trace-norm majorant. With `H^2>=1/2`, the integral equals

\[
\frac1{2\pi}\int_{\mathbb R}\frac{dt}{1/2+t^2}
=\frac{\sqrt2}{2},
\]

so the trace-norm bound is `4 sqrt(2)`. Since the massive full Pfaffian is
strictly positive, the usual derivative of the finite Pfaffian polynomial
can be divided by it on `m>0`. Its factor `1/2` is retained:

\[
|\nabla_e\log\operatorname{Pf}(CD_m)|
\le\frac12\frac{|1-m|}{\min(m,1)}\,4\sqrt2
=\frac{2\sqrt2|1-m|}{\min(m,1)}.
\]

There is no hidden dimension factor in this operator-times-trace-norm bound.
There is also no uniform zero-mass extension: the explicit right-hand side
diverges at `m=0`. Changes of many links must pay the sum of their lengths.
The compact-support gauge-factor derivative is a separate term.

## 3. Complete flat-holonomy calculation: accepted

The constant fundamental temporal link `(1+i sigma_3)/sqrt(2)` has adjoint
square `diag(-1,-1,1)`. On the full two-slice temporal translation the fixed
antiperiodic seam then gives charged eigenvalues `+1,-1`, each twice, and
neutral eigenvalues `+i,-i`, each once. All plaquettes remain the identity.
This is an actual admitted gauge field with the original temporal seam.

The charged modes number 128: eight massless overlap zeroes and 120 unit
eigenvalues. On each of the eight spatial momentum choices the neutral
block has `H_0=2k +/- i gamma_4`, giving 64 further modes and the full
192-mode count. The massive neutral conjugate-pair product is exactly

\[
m^2+(1-m^2)\frac12\left(1+\frac{2k}{\sqrt{4k^2+1}}\right).
\]

Its exponent `2 binomial(3,k)` in the Pfaffian follows from the complete
conjugate-pair multiplicities and the independently fixed global Pfaffian
sign. This use of the square identity does not redefine the measure as a
chosen determinant root.

The eight source vectors are real, orthonormal, and lie in the complete
kernel. Their restricted charge form has Pfaffian one. A complete real
orthogonal change of all 192 coordinates, with determinant one, isolates
that kernel only for calculation. No coordinates are removed. Saturating
all eight gives the coefficient of `m^4` in the full massive Pfaffian:

\[
\frac14
\left(\frac{\sqrt5+2}{2\sqrt5}\right)^6
\left(\frac{\sqrt{17}+4}{2\sqrt{17}}\right)^6
\left(\frac{\sqrt{37}+6}{2\sqrt{37}}\right)^2>0.
\]

The bordered matrix keeps all 192 original variables and eight source
variables; its source-order sign is `(-1)^28=1`. The vacuum is exactly zero
at zero mass; the saturated coefficient is exactly nonzero. The example has
index zero and does not settle the general index-`4Z` problem. It also does
not disprove a gauge-integrated source estimate: it disproves only a
pointwise uniform inverse estimate on the admitted domain.

## 4. Actual replay and accepted scope

Executed:

```
python3 -I -B n1/research/overlap_adjoint_20261205/verify_overlap.py --output /workspace/scratch/7fde65b52432/overlap_measure_review_replay.json
```

Exit code zero. The run reported 53 exact symbolic checks, one floating-point
cross-check of the direct Pfaffian algorithm, three complete 192-dimensional
lattice diagnostics, and the complete 200-dimensional bordered-source check.
The dedicated [reviewer replay receipt](measure_reviewer_replay.json) records
that run and the exact checker digest. This is a distinct-agent replay of the
same checker, not an independently implemented numerical algorithm. Floating
residuals remain diagnostics and are not promoted to exact proofs.

**Decision:** accept the bounded analytic claims in the two reviewed notes.
They supply marked microscopic locality, a massive local-weight response,
and a genuine saturated-source example for the separate overlap route.
They do not close interacting reflection positivity, massless source
uniformity, a renormalized critical trajectory, the ultraviolet induction,
continuum existence, or any Wilson score gate. No construction-score change
is recommended by this review alone.
