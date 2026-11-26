# Positive transfer, absolute normalization and the invariant source norms

**24 November 2026. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, operator-extraction agent.**

Task stage45-mean-row-20261124, [Issue 83](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/83),
bounded child of Issue 72. Route: Wilson–Majorana; unchanged C14/C15
criteria. Input dc83e119eb1fd5ed4f85ca69f6e56087546cc824, tree
d981585c0d3f04f38ff74783b019e559af300e13. Bounded authoring scope:
n1/research/stage45_mean_row_20261124/sources/.

First missing estimates: complete physical signed-source normalization
and a usable invariant field-radius bound for the actual physical
Gaussian mean. This note proves two exact obstructions to specific
proposed inferences and the full coefficient-norm comparison. It does
not close C14 or C15. The prior interface proof at
41ca9f2222ed41fe1427d6cc2cf5f1f88b30477a remains frozen.

## 1. Exact positive-transfer counterexample to a general inference

Let the history labels take all three values \(1,2,3\), let \(N\ge1\)
be the number of periodic time steps, and use normalized counting
measure \(3^{-N}\) on all histories. The fixed history basis is part
of this example. Define the full matrix
\[
 T=
 \begin{pmatrix}
 1&-1/4&-1/4\\
 -1/4&1&-1/4\\
 -1/4&-1/4&1
 \end{pmatrix}.
 \tag{1}
\]
Its eigenvalues are \(1/2,5/4,5/4\), so \(T/3\) is strictly positive
and has eigenvalues \(1/6,5/12,5/12\).

Retain the full canonical Fock space of six complex fermion modes,
equivalently twelve Majorana coordinates. Tensor \(T/3\) with its
identity operator. The full transfer is strictly positive. The
canonical operators are the identity on the three-label factor
tensored with the usual six annihilation operators and their
adjoints. Thus every canonical anticommutation relation holds on
the complete space, which has dimension \(3\cdot2^6\).

For a closed history \(x_{N+1}=x_1\), its signed weight is
\(\prod_{\ell=1}^N T_{x_\ell x_{\ell+1}}\). Tracing all Fock states
gives exactly \(2^6\). Hence the signed thermal partition is
\[
 \begin{split}
 Z&=\frac{2^6}{3^N}
        \sum_{x_1,\ldots,x_N=1}^{3}
              \prod_{\ell=1}^N T_{x_\ell x_{\ell+1}}\\
  &=\frac{2^6}{3^N}\left[(1/2)^N+2(5/4)^N\right]\\
  &=2^6\left[(1/6)^N+2(5/12)^N\right]>0.
 \end{split}
 \tag{2}
\]
The matrix obtained by taking the absolute value of **each entry**
of (1) has eigenvalues \(3/2,3/4,3/4\). Thus
\[
 Z_{\rm abs}
 =\frac{2^6}{3^N}\left[(3/2)^N+2(3/4)^N\right],
 \qquad
 \boxed{\displaystyle
 \frac{Z_{\rm abs}}{Z}\ge\frac13\left(\frac65\right)^N.}
 \tag{3}
\]
The numerator is at least \((2^6/3^N)(3/2)^N\).
The denominator is at most \((2^6/3^N)3(5/4)^N\), proving (3)
for every \(N\). At \(N=3\), the ratio is exactly \(45/43\).
The lower bound in (3) grows without bound.

For every canonical linear fermion row, the same canonical
anticommutation proof gives its usual bounded operator norm on
this tensor product. All finite source coefficients and all Fock
occupation degrees remain. Nevertheless the bounded history
spectator
\[
 \prod_{\ell=1}^N
       \left(2\,\delta_{x_\ell,x_{\ell+1}}-1\right)
 \tag{4}
\]
has normalized expectation \(Z_{\rm abs}/Z\). Its absolute value
is one on every history. The Kronecker function in (4) is a
polynomial function on this finite label set, if desired.

The spectral absolute value of the positive operator \(T\) is
\(T\) itself. It must not be confused with its entrywise absolute
matrix in the specified history basis. Changing the basis changes
the history-spectator problem; it is not a proof of its original
absolute norm.

This example disproves an inference from positive thermal transfer
and complete canonical anticommutation alone. It is not an actual
Wilson gauge model and proves no divergence of the Wilson
absolute-to-signed partition ratio.

The distinction persists even when the unscaled matrix \(T(t)\)
tends to the identity; the normalized transfer then tends to \(I/3\).
Replacing every \(-1/4\) in (1) by \(-t\), with \(0<t<1/2\), gives
the eigenvalues \(1-2t,1+t,1+t\) and the exact bound
\[
 \frac{Z_{\rm abs}}{Z}\ge
 \frac13\left(\frac{1+2t}{1+t}\right)^N.
 \tag{5}
\]
For \(t=cg^2\le1/4\), with fixed \(c>0\),
\[
 \log\frac{Z_{\rm abs}}{Z}
 \ge \frac23 Ncg^2-\log3,
 \quad
 \log\frac{1+2t}{1+t}
 =\int_{1+t}^{1+2t}\frac{du}{u}
 \ge\frac{t}{1+2t}\ge\frac{2t}{3}.
 \tag{6}
\]
This remains an abstract transfer example, not a statement about
the Wilson critical-mass coefficient.

## 2. What actual Wilson doubling proves

Use the original oriented physical Pfaffian
\[
 w_m(U)=\frac{\operatorname{Pf}(CD_W(m;U))}
                    {\operatorname{Pf}(C)},
 \qquad
 Z_m=\int dU\,e^{-S_W/g^2}w_m(U)>0.
 \tag{7}
\]
The [positive thermal denominator](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dc83e119eb1fd5ed4f85ca69f6e56087546cc824/n1/research/stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md)
is proved on the common signed interval \(|m|\le1/2592\).
Define here \(Z_g\) to be the same gauge
integral with no fermion factor, and \(Z_2\) the same gauge integral
with two complete identical Majorana factors:
\[
 Z_g=\int dU\,e^{-S_W/g^2},
 \qquad
 Z_2=\int dU\,e^{-S_W/g^2}w_m(U)^2
    =\int dU\,e^{-S_W/g^2}\det D_W(m;U).
 \tag{8}
\]
Both replicas share the original gauge field; \(Z_2\) is not
\(Z_m^2\). Cauchy–Schwarz gives the legitimate doubled inequality
\[
 \boxed{\displaystyle
 \frac{Z_{\rm abs}(m)}{Z_m}
 \le\left(\frac{Z_gZ_2}{Z_m^2}\right)^{1/2}.}
 \tag{9}
\]
Therefore a sufficient additional theorem would be a bound,
uniform on the required critical mass trajectory,
\[
 \log Z_g+\log Z_2-2\log Z_m\le B
 \tag{10}
\]
with a specified finite constant \(B\) independent of cutoff and
the volumes in the claimed regime. Transfer positivity alone gives
neither (10) nor a lower bound on the average sign. It compares no
such shared-gauge replica free-energy difference. A reflection
argument likewise has to prove the required comparison between
its doubled positive partition and the original denominator.

Equation (10) is sufficient, not necessary: even a nonnegative
Pfaffian can fluctuate enough that the Cauchy–Schwarz upper bound
is much larger than its exact ratio one.

For every original or retained source coefficient \(J_I\), the
same exact calculation gives
\[
 \frac1{Z_m}\int dU\,e^{-S_W/g^2}|J_I(U)|
 \le \frac{\sqrt{Z_g}}{Z_m}
       \left(\int dU\,e^{-S_W/g^2}|J_I(U)|^2\right)^{1/2}.
 \tag{11}
\]
The square means \(J_I\overline{J_I}\), with the conjugated external
source coefficients in the second replica when the original rows
are complex. It retains saturated sectors. Summing (11) with all
prescribed source weights is valid, but its uniform bound is an additional replica
source estimate. Scalar positivity does not prove it.

## 3. Exact physical smearing is already controlled on its stated class

The [PR 80 source-metric theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/787fb8827a36e69d3ba0f25cefe5a3112d5ce82f/n1/research/team_20261124/c14/canonical_source_metric_20261125/proof.md)
proves, for \(m>-1\), the full linear bound
\[
 \|\widehat{h\lambda}\|
       \le\frac{\|h\|_2}{\sqrt{m+1}},
 \qquad
 \left\|\widehat{\prod_{s=1}^r(h_s\lambda)}\right\|
       \le\left(\frac2{m+1}\right)^{r/2}
                       \prod_{s=1}^r\|h_s\|_2 .
 \tag{12}
\]
The second formula maps the whole coincident polynomial and keeps
its contacts. The spinor and color row is complete.

Here \(a\) is the original lattice spacing. For a spatially
slice-local physical row, the exact normalization is
\[
 \left(\sum_x\|a^{5/2}f(t,x;U_t)\|^2\right)^{1/2}
       =a\left(a^3\sum_x\|f(t,x;U_t)\|^2\right)^{1/2}.
 \tag{13}
\]
Thus the proven spacetime bound uses
\[
 \frac{a}{\sqrt{m+1}}
       \sum_t\sup_{U_t}
          \left(a^3\sum_x\|f(t,x;U_t)\|^2\right)^{1/2}.
 \tag{14}
\]
It is uniform for a bounded physical test norm and a trajectory
staying in a compact subinterval of \(m>-1\). Each insertion must
have the actual slice locality and physical gauge invariance used
by the same-space thermal trace theorem.

An arbitrary bounded function of the complete four-dimensional
gauge history is not a multiplication operator at one slice.
Its decomposition into actual physical time words must pay its
projective operator cost. The polynomial-duality theorem in the
published interface packet shows that bounding all such polynomial
spectators only by their compact supremum would already bound
\(Z_{\rm abs}/Z_m\). No change of the source norm removes that
obligation while preserving the claimed spectator class.

There is a separate complete-composite limitation. Let \(V_s\)
denote the number of original spatial sites, as in PR 80. That proof gives
that the bare scalar at one physical spatial torus has operator norm
at least \(6V_s/(m+7)\); every gauge-invariant scalar identity
subtraction leaves norm at least \(3V_s/(m+7)\). Both endpoints
have physical-state witnesses. This concerns the operator norm,
not a lower bound on a thermal expectation; renormalized
distributional or energy-domain estimates remain possible.

## 4. An exact finite thermal obstruction in the existing global C10 norm

Use the flat background of [PR 73, mass precision, section 1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/666f5a0dbfa2b79e97d8958f76fa791bce7504b5/n1/research/critical_closure_20261125/mass/critical_mass_precision.md).
Every spatial link is the identity. Temporal links are the identity
except on the seam, where they equal \(i\sigma_3\). Every
plaquette is the identity. On the two transverse adjoint color
directions the adjoint seam is minus the identity, so its product
with the physical antiperiodic sign is the identity.

Let \(v\) be any unit complete spinor/color test vector on which
that adjoint seam acts by minus one; all four spinor entries remain
available. It is only a test vector for the full operator.
No other physical coordinate or source is removed.

Write \(V_f=81V_c\) for the fine and coarse site counts. The
unit-normalized coherent constant fields are
\[
 \lambda(x)=\frac{v}{\sqrt{V_f}},
 \qquad
 \chi(X)=\frac{v}{\sqrt{V_c}}.
 \tag{15}
\]
Each complete block contains 81 sites and each coefficient of \(Q\)
is \(1/9\). The root paths within these blocks have identity
transport on this field. Therefore
\[
 Q\lambda=\frac{81}{9}\frac{v}{\sqrt{V_f}}
                 =\frac{v}{\sqrt{V_c}}=\chi,
 \qquad
 Q^\dagger\chi=\frac19\frac{v}{\sqrt{V_c}}
                 =\frac{v}{\sqrt{V_f}}=\lambda.
 \tag{16}
\]
Every covariant shift fixes \(\lambda\), so the **full** Wilson
operator gives \(D_W(m)\lambda=m\lambda\).
With the existing fine precision \(L=D_W(m)+Q^\dagger Q\) and its
[proved inverse](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dc83e119eb1fd5ed4f85ca69f6e56087546cc824/n1/research/stage30_20261124/wilson/fine/gap_and_locality.md)
\(G=L^{-1}\),
\[
 L\lambda=(1+m)\lambda,\qquad
 \sqrt3\,GQ^\dagger\chi=\frac{\sqrt3}{1+m}\lambda.
 \tag{17}
\]
For \(m>-1\) on a domain where the full inverse exists,
\[
 \boxed{\displaystyle
 \|\sqrt3\,GQ^\dagger\|_{\ell^2\to\ell^2}
       \ge\frac{\sqrt3}{1+m}.}
 \tag{18}
\]
At \(m=0\) the displayed unit vector is expanded by exactly
\(\sqrt3\). The common signed fine-gap domain includes this
configuration. For \(m=-cg^2\) with \(0<cg^2\le1/2592\), (18)
is \(\sqrt3/(1-cg^2)\).

The actual normalized averaged gauge kernel is positive on this
coherent compact history. The compact supremum in the local/global
norms therefore cannot omit it. This statement is an exact finite
background operator test, not a claim that this background dominates
the physical gauge integral.

The C10 invariant exterior norm assigns a field row its **global**
Hilbert norm. Its linear mean operator bound consequently uses
the norm in (18). A blockwise sum of internal operator norms below
one is not that global Hilbert operator norm.

There is no conflict with the existing C10 contraction theorem.
Its conditional **contact-reference** mean is
\(Q^\dagger\chi/\sqrt3\), with norm \(1/\sqrt3\). The physical
Gaussian completion in (17) is instead
\(\sqrt3GQ^\dagger\chi\), with covariance \(GC^{-1}\).
These are two different exact decompositions of the same full
density. Replacing one by the other without its complete
interaction/reference factors changes the norm estimate.

## 5. Explicit comparison with the canonical local coefficient norms

The [existing C10 norm](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dc83e119eb1fd5ed4f85ca69f6e56087546cc824/n1/research/stage30_20261124/wilson/joint_density_norm.md)
is the projective exterior norm built from
\(h\|f\|_2+\sum_j\rho_j|c_j|\). The
[C11 local theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dc83e119eb1fd5ed4f85ca69f6e56087546cc824/n1/research/stage35_followup_20261124/gauge/curved_operator_extension.md)
and [complete C13 extraction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dc83e119eb1fd5ed4f85ca69f6e56087546cc824/n1/research/stage40_connected_20261124/extraction/full_output_finite_cutoff_extraction.md)
use the stronger absolute canonical Taylor/Grassmann coefficient
norm. Retained root frames are fixed norm parameters, and the
compact supremum is taken over them. Those definitions do not
transport every external field to a common interaction anchor.

For a coefficient of retained degree \(r\) on support \(Y\), the
complete field dimension is at most \(12|Y|\). Cauchy–Schwarz on
its canonical exterior coefficients and the exterior Gram
determinant bound give
\[
 \boxed{\displaystyle
 \|F_{Y,r}\|_{\rm C10}
 \le\|F_{Y,r}\|_{\rm canonical}
 \le\sqrt{\binom{12|Y|}{r}}\,
                       \|F_{Y,r}\|_{\rm C10}.}
 \tag{19}
\]
The last inequality is first applied to each full wedge
decomposition and then to its infimum. Source tags keep their
original weights. Their row norm is an additive weighted sum,
so expanding only the external tags and summing their complete
coefficients adds no extra factor.

The displayed comparison is pointwise in the background and for
each fixed bosonic coefficient. Any subsequent sum of Taylor
coefficients, source weights or separate compact suprema must be
identical on both sides. Equations (19)–(21) also hold with such
identical stronger aggregation. This gives a strengthened C10
companion when separate coefficient suprema or Taylor sums are
used; it is not a bound supplied by the original C10 theorem.
The original C10 norm takes the compact supremum after the full
projective polynomial norm and contains no coarse Taylor slot.
In particular, a supremum of a coefficient sum is not silently
replaced by a sum of coefficient suprema.

For every retained degree together, (19) gives the safe comparison
\[
 \|F_Y\|_{\rm canonical}
       \le 2^{6|Y|}\|F_Y\|_{\rm C10}.
 \tag{20}
\]
Thus a sufficient support-exponent reserve is \(6\log2\).
This is a stated sufficient constant, not a claim of optimality.

A volume-independent comparison at the same exponent is impossible
on the full exterior algebra. At each of \(n\) distinct sites take
a unit row with all twelve canonical coefficients of modulus
\(1/\sqrt{12}\), and wedge the rows. Its projective norm is
exactly one: its exterior Hilbert norm is one and its displayed
wedge decomposition costs one. Its canonical coefficient norm
is exactly \(12^{n/2}\). These are test polynomials in the
complete exterior/source algebra, not a claim that the physical
gauge-invariant output attains this ratio. Even \(n\) imposes
only even fermion parity. Thus any all-degree support conversion with one
uniform prefactor must pay at least \((\log12)/2\) per site on
this family. The admitted C11 input support exponent is less than
\((2^{24}\pi^2)^{-1}\), by section 1 of the cited local theorem.
It does not provide that fixed reserve.

There is a possible **different** invariant companion: assign a
field row \(h\sum_x\|f_x\|_2\), where each \(f_x\) retains the
complete twelve-dimensional internal space, and take the same
projective exterior construction and source weights. Denote this
explicitly proposed norm by a subscript “site”. It obeys
\[
 \|F\|_{\rm C10;h,\rho}
 \le\|F\|_{\rm site;h,\rho}
 \le\|F\|_{\rm canonical;h,\rho}
 \le\|F\|_{\rm site;\sqrt{12}h,\rho}.
 \tag{21}
\]
The last radius factor is sharp already for one unit flat
twelve-coordinate row at one site. It preserves every source
weight and field; it is a norm comparison, not a change of the
physical source normalization.

For this proposed norm, use \(V\) for the complete input polynomial
and \(F\) for the original full source-row matrix, as in the
[existing Gaussian source identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dc83e119eb1fd5ed4f85ca69f6e56087546cc824/n1/research/stage30_20261124/wilson/fine/source_module.md).
Keep its actual original-source shift.
Its complete weighted internal-column bound, denoted by the existing
source-radius notation \(h_\eta\), is
\[
 h_\eta=\sup_x\sum_j\rho_j
           \|(GC^{-1}F^T)_{xj}\|_2.
\]
Each displayed column has all twelve internal coordinates at \(x\).
The complete Gaussian row argument gives the finite-polynomial estimate
\[
 \begin{split}
 &\left\|\mathbb E\,
 V(\sqrt3GQ^\dagger\chi-GC^{-1}F^T\eta+\zeta,\eta)
                         \right\|_{\rm site;h',\rho}\\
 &\quad\le
 \|V\|_{\rm site;\,
 h'\sup_x\sum_X\|\sqrt3GQ^\dagger(x,X)\|_{\rm op}
                 +h_\eta+\sqrt{\|GC^{-1}\|_{\rm op}},\,\rho}.
 \end{split}
 \tag{22}
\]
The mean inequality is the internal block-row sum. The covariance
part is the full Pfaffian Gram bound and introduces no source
degree cutoff or Wick factorial. On-site unitary gauge rotations
preserve the block norms, including independent cell-root
rotations.

The exact source prefactor
\[
 \exp\!\left[\sqrt3\,\eta^TFGQ^\dagger\chi
                  -\tfrac12\eta^TFGC^{-1}F^T\eta\right]
\]
and the full scalar/retained Gaussian prefactors remain outside
the substitution in (22), precisely as in the original complete
Gaussian identity. Their actual full coefficient norms must be
bounded separately; (22) does not discard or absorb them.

Equation (22) explains the genuine possible use of an invariant
block-row estimate. It does not prove the required uniform block
bound on the full background/complex domain. It also retains
the Gaussian radius reserve. For a connected analytic theorem,
every kernel atom, analytic coefficient and support/root cost
must still be included.

The current canonical C11/C13 theorems cannot be applied directly
to a bound only in this weaker companion at the same field radius
and support exponent. One must either pay (20) or (21), with an
actual available reserve, or prove the full local integration,
extraction and remainder estimates directly in the proposed norm.
The latter could be a valid extension using the unchanged fields
and source algebra. It is not established by the present
pointwise mean diagnostics.

## 6. Exact remaining inputs

The three claims are distinct:

1. Canonical anticommutation plus positive thermal transfer
   controls the already proved slice-local physical source class.
2. The required arbitrary-history spectator norm still needs
   the actual \(Z_{\rm abs}/Z_m\) bound or a proved equally
   sufficient normalization mechanism. The doubled criterion
   (10) is one explicit sufficient missing input.
3. The existing global invariant C10 norm cannot contract the
   physical Gaussian mean, by the allowed finite thermal
   witness (18). A local internal-block invariant companion
   remains possible, with the precise norm and radius costs
   above and a new complete local proof still required.

None of these calculations establishes a divergence of the
actual Wilson average-sign ratio, a critical mass trajectory,
full C14/C15 closure or additional completion points.

## 7. Exact finite certificate and its scope

The standard-library program
[verify_source_norm_obstructions.py](verify_source_norm_obstructions.py)
uses integer and rational arithmetic, including rational real and imaginary
parts. Its deterministic output is
[source_norm_obstructions_certificate.json](source_norm_obstructions_certificate.json).
It records the exact input commit and tree, and the proof and program hashes.
The complete checks that passed are:

| Finite statement | Exact scope |
|---|---|
| Signed and entrywise-absolute transfer powers | All powers from 1 through 48; explicit exact partition, ratio and lower-bound controls at 1, 2, 3, 6, 9, 12, 24 and 48 steps. |
| Full periodic history sums and the bounded spectator | All 9,840 histories with lengths 1 through 8. |
| Full six-mode canonical anticommutation | All 144 ordered anticommutator matrix identities on all 64 occupations; the transfer tensor has dimension 192. |
| Full allowed thermal lattice | All 486 fundamental plaquettes on the fine \(3^4\) torus; the adjoint seam signs and all 16 Clifford matrix identities. |
| Full Wilson and fine-precision test | All 12 coarse basis vectors, every one of the 972 fine coordinates, and the three masses \(0,1/2592,-1/2592\): 34,992 Wilson equalities and 34,992 precision equalities. |
| Norm constants | All 1,648 binomial dimension inequalities on 1 through 16 sites, and every one of the 22,620 exterior coefficients of the disjoint full twelve-coordinate wedge families on 1 through 4 sites. |

The gamma matrices use the pinned transfer basis, explicitly recorded in
[the original source-link theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dc83e119eb1fd5ed4f85ca69f6e56087546cc824/n1/research/stage30_20261124/wilson/ward/source_link_derivative.md):
the temporal matrix is diagonal with entries \(1,1,-1,-1\), and each
spatial matrix has upper-right block \(i\sigma_i\) and lower-left block
\(-i\sigma_i\). The matrix formula retains every spinor index.
The four third-color constant probes are tested too. Their full residual
has squared norm \(4/3\); they are not discarded when checking the eight
covariantly constant probes.

The program checks the full stencil identity in (17). It does not
construct the entire inverse: its use in (18) relies on the separately
proved compact fine gap. Nor does the program enumerate arbitrarily long
source histories. The full tensor identity and canonical algebra, rather
than a truncation of that source family, prove their preservation.
The norm-family tests concern the full exterior algebra and claim no
gauge-invariant physical interaction with the extremal ratio.

Generation and read-only replay commands, from the repository root:

~~~sh
python3 -I -B n1/research/stage45_mean_row_20261124/sources/verify_source_norm_obstructions.py --write
python3 -I -B n1/research/stage45_mean_row_20261124/sources/verify_source_norm_obstructions.py --check
~~~

The first command creates the certificate; the second compares exact
bytes. Neither finite check supplies the uniform replica, analytic
locality or next-input estimates left open in section 6.
