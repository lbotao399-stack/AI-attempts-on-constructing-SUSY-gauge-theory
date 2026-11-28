# Wilson–Majorana: exact normalization and the temporary-mass endpoint

Status: candidate completion of C08 on the Wilson–Majorana route,
subject to independent review. This is a comparison of masses at each
fixed cutoff. It is not an interacting critical-mass theorem and does
not identify zero bare Wilson mass with zero renormalized soft mass.

## 1. One regulator and one mass interval

Use the full compact `SU(2)` link integral on a periodic spatial lattice
and a periodic gauge-time direction. The single adjoint Majorana gluino
has **antiperiodic** temporal boundary condition. The temporal gauge
holonomies are retained and Haar integrated. Use the ordinary Wilson
plaquette weight

\[
 W_\beta(U)=\exp[-\beta(1-\tfrac12\operatorname{tr}_{\mathbf2}U)],
 \qquad \beta>0.                                             \tag{1}
\]

For this note let `V_s` be the number of spatial sites, `N_t` the temporal
period, and `V=V_s N_t` the four-dimensional site count. The Wilson
parameter is one. The adjoint covariant shifts `T_mu` include the
antiperiodic sign when crossing the temporal seam. They are real
unitary operators on the site-color space. The four-component spinor
indices are kept throughout.

The field and mass convention shared by this research packet is

\[
 \begin{aligned}
 D_W(m)&=m+4-\sum_{\mu=0}^3
 \left[\frac{1-\gamma_\mu}{2}T_\mu
             +\frac{1+\gamma_\mu}{2}T_\mu^\dagger\right],\\
 S_f(m)&=\tfrac12\lambda^T C D_W(m)\lambda .                 \tag{2}
 \end{aligned}
\]

The normalized Berezin orientation is the fixed one for which the
Gaussian with `D=1` has integral one. Equivalently, a source-free
Gaussian equals `Pf(CD)/Pf(C)`, with `C` on the full site-spin-color
space. This uses a fixed sign and never changes it with the background.
All source coefficients are the complete Gaussian Pfaffian minors.

Work on the closed mass interval

\[
 |m|\le\varepsilon,\qquad\varepsilon=1/2592.                 \tag{3}
\]

It contains zero and both signs. The same interval is used in the
packet's fine-block gap theorem. No gap of the physical `D_W(m)` is
assumed here.

The earlier positive transfer uses

\[
 D_\kappa=1-\kappa\sum_\mu
       [(1-\gamma_\mu)T_\mu+(1+\gamma_\mu)T_\mu^\dagger].
\]

Its exact relation to (2) is

\[
 \boxed{\displaystyle
 \kappa=\frac1{2(m+4)},\quad
 D_W(m)=(m+4)D_\kappa,\quad
 \chi_{\rm transfer}=\sqrt{m+4}\,\lambda
                   =\frac{\lambda}{\sqrt{2\kappa}}.}         \tag{4}
\]

There are `12V` Grassmann coordinates, so

\[
 \mathrm d_C\lambda=(m+4)^{6V}\mathrm d_C\chi_{\rm transfer},
 \quad Z_m=(m+4)^{6V}Z_\kappa,
 \quad Z_\kappa=(2\kappa)^{6V}Z_m.                           \tag{5}
\]

An insertion of degree `r` in `lambda` also carries the factor
`(m+4)^{-r/2}` when expressed in the earlier transfer fields. These
factors are part of the exact normalization, not adjustable constants.
For (3), `kappa` stays in a compact subinterval of `(0,1/6)`.

The inputs used below are the pinned
[one-Majorana positive transfer](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/11cdc3207decc85fb4fb053057bf122dde6e9be2/n1/research/continuum_20261124/all_slab_majorana_transfer.md)
and
[source-faithful physical thermal trace](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md),
Sections 1–5. Their source map retains the coincident contacts and all
fermionic degrees. No pointwise sign of a many-time Pfaffian is required.

## 2. Explicit positive lower bound for the periodic thermal partition

Let `T` be the previous positive trace-class transfer operator on the
physical invariant Hilbert space and let `b` be its invariant open-slab
boundary vector. The previous exact identities give

\[
 Z_{1,\kappa}=\|b\|^2,
 \qquad Z_{2,\kappa}=\langle b,Tb\rangle,
 \qquad Z_{2,\kappa}\ge a_0^{3V_s}Z_{1,\kappa}^2,             \tag{6}
\]

where `a_0` is the Haar integral of (1). The largest eigenvalue of `T`
on the physical space is at least its Rayleigh quotient on `b`.
The antiperiodic partition is the **ordinary** physical trace. Therefore

\[
 \begin{aligned}
 Z_\kappa
 &=\operatorname{Tr}_{\rm physical}T^{N_t}\\
 &\ge\left(\frac{Z_{2,\kappa}}{Z_{1,\kappa}}\right)^{N_t}
 \ge [a_0^{3V_s}Z_{1,\kappa}]^{N_t}.                         \tag{7}
 \end{aligned}
\]

The one-slice bound is
`Z_{1,kappa}>=Z_{g,1}(1-6 kappa)^{6 V_s}`. There are `3V_s`
spatial plaquettes, and (1) lies between `exp(-2 beta)` and one.
Consequently

\[
 a_0\ge e^{-2\beta},\qquad Z_{g,1}\ge e^{-6\beta V_s}.
\]

Combining (5)–(7) gives the useful bound in the packet's mass convention:

\[
 \boxed{\displaystyle
 Z_m\ge e^{-12\beta V}(m+1)^{6V}
       \ge e^{-12\beta V}(1-\varepsilon)^{6V}>0
       \quad (|m|\le\varepsilon).}                         \tag{8}
\]

Here `(m+4)(1-6 kappa)=m+1` exactly. The proof works for negative
`m` in (3), despite possible zero or negative **background** Pfaffians.
The trace and Rayleigh quotient are on the same physical Hilbert space.
There is no quotient of a full-Hilbert and physical partition function.

Equation (8) concerns the untwisted external center background. A general
closed center background has the exact covariance law in the companion
axial note, but no positive-transfer lower bound is inferred for it.
Periodic Majorana time would instead give a parity trace; it is not used.

## 3. Every finite source coefficient, before background division

Fix `2k` ordered lattice gluino row functionals `F_1,...,F_{2k}`. They
may depend on all the gauge links. Assume their Euclidean row norms have
a declared uniform bound. No differentiability in the mass is needed:
the physical rows are held fixed while the mass is varied. Odd total
degree has coefficient zero by exact fermion parity.

The unnormalized coefficient is the Gaussian Berezin integral of
`(F_1 lambda)...(F_{2k} lambda)` with (2). Expand it in complementary
Pfaffian minors. For complex `|m|<=1`, each directed pair

\[
 \frac{1-\gamma_\mu}{2}T_\mu
       +\frac{1+\gamma_\mu}{2}T_\mu^\dagger
\]

is unitary, since its two spin subspaces are orthogonal and the shifts
commute with the spin matrices. Thus `||D_W(m)||<=9`. Every complementary
Pfaffian minor has modulus at most `9^{6V-k}` by its determinant square.
Cauchy–Binet and the Gram determinant bound for the source rows give

\[
 |P_{m,F}(U)|\le
 \binom{12V}{2k}^{1/2}\,9^{6V-k}
                  \prod_{j=1}^{2k}\|F_j(U)\|_2.              \tag{9}
\]

Indeed the sum of squared `2k`-column source determinants is
`det(F F^dagger)`, bounded by the product of the squared row norms.
Cauchy–Schwarz on the complementary minors then proves (9), including
the empty coefficient `k=0`. It uses the full spin-color matrix.

The coefficient is an entire polynomial in `m`. A Cauchy circle of
radius `1/2` about any real mass in (3) lies inside `|m|<1`.
Therefore its first mass derivative is bounded by twice the right
side of (9). This holds also at exact kernels. No minor has been divided
by a background Pfaffian or inverse singular value.

Let `O(U)` be any bounded measurable gauge test with `|O|<=1`. Integrating
the derivative bound costs no extra factor, since the gauge weight is
at most one and product Haar has mass one. Using (8) twice to difference
the two normalized ratios gives, for any `m,m'` in (3),

\[
 \boxed{\displaystyle
 \sup_{|O|\le1}
 \left|\langle O\,(F\lambda)_1\cdots(F\lambda)_{2k}\rangle_m
       -\langle O\,(F\lambda)_1\cdots(F\lambda)_{2k}\rangle_{m'}\right|
 \le 4|m-m'|\binom{12V}{2k}^{1/2}
     \left(\sup_U\prod_{j=1}^{2k}\|F_j(U)\|_2\right)
     9^{12V-k}e^{24\beta V}(1-\varepsilon)^{-12V}.}            \tag{10}
\]

For completeness, write the common lower bound in (8) as `L` and the
right side of (9) as `M`. The two terms in the difference are bounded
by `2|m-m'|M/L` and `2|m-m'|M9^{6V}/L^2`. Since `L<=1` and
`9^{6V}>=1`, their sum is at most `4|m-m'|M9^{6V}/L^2`, which is (10).

Taking the supremum over bounded gauge tests proves convergence of the
corresponding signed or complex source measures in total variation.
Polynomially many terms and polynomially bounded prefactors are included
by summing (10). In particular the result covers gauge-dependent smooth
physical tests, including tests spread over many time slices, without
requiring each separate colored component to preserve a physical
transfer subspace. The transfer was used for normalization; the complete
minor estimate supplies this larger coefficient class.

## 4. One mass sequence for every fixed polynomial source family

Take `N` sites in each direction, with `3` dividing `N`, fixed physical
period `ell`, spacing `a=ell/N`, and

\[
 \beta_N=\frac{4\log N}{K},\qquad K>0\ \hbox{fixed}.          \tag{11}
\]

For a fixed source family, choose `C_F>=1`, `p>=0` and integer `k` so
that the number of terms, their scalar coefficient bounds, and every
row norm are at most `C_F N^p`, and every term has degree at most `2k`.
Physical fermion rows include their prescribed `a^{5/2}` sampling factor
in these bounds. The elementary estimate
`binom(12N^4,2j)^{1/2}<=(12N^4)^k` for `j<=k` turns (10) into

\[
 \sup_{|O|\le1}|\langle O\mathcal O_N\rangle_m
                         -\langle O\mathcal O_N\rangle_{m'}|
   \le |m-m'|\exp[C_{K,F}N^4\log N],                         \tag{12}
\]

for `N>=3`. One valid explicit choice is

\[
 C_{K,F}=\frac{96}{K}
     +12\log\frac9{1-\varepsilon}
     +(2k+2)p+4k+\log4+k\log12+(2k+2)\log C_F.              \tag{13}
\]

Choose the single cell-mass sequence

\[
 \boxed{m_N=N^{-N^5}.}                                      \tag{14}
\]

For every fixed source family and every
`N>=max(3,ceil(2 C_{K,F}))`, equations (12)–(14) give

\[
 \sup_{|O|\le1}|\langle O\mathcal O_N\rangle_{m_N}
                      -\langle O\mathcal O_N\rangle_0|
     \le N^{-N^5/2}.                                       \tag{15}
\]

The sequence (14) is independent of the source family; only the
threshold is family dependent. Its physical mass is
`m_N/a=ell^{-1}N^{1-N^5}`, which tends to zero. The same estimate holds
from negative mass. More generally it holds for an arbitrary center
sequence in `[-epsilon/2,epsilon/2]` and a perturbation of magnitude
`m_N`, with both masses kept in (3).

## 5. Retained strata and precise completion scope

The Wilson regulator on the full compact link space has no imported
native finite-spacing integer index or exact chiral sector selection.
Every link configuration and every exact kernel stratum is retained in
the polynomial coefficients used above. Restricting a numerator by an
indicator of any chosen gauge event is permitted by (10), and does not
discard its saturated minors. No assertion that singular strata have
zero Haar measure is used.

This proves the complete C08 temporary-mass endpoint statement on the
declared Wilson route and thermal boundary convention, subject to its
independent review and the route's separate C01 input. It does not prove
B08 critical-mass tuning, a massless endpoint after an infinite-time
ground-state limit, convergence between different spacings, or a
continuum supersymmetry identity. The Wilson axial breaking remains
explicit at `m=0`.

## 6. Executed finite identities

`verify_axial_mass.py` uses the temporal-diagonal four-spinor convention
of the pinned transfer proof. On full 24-dimensional Wilson–Majorana
matrices with antiperiodic time it checks the field-rescaling powers
and the complete bordered source identity for degrees zero, two, four
and six, at zero mass and at both interval endpoints. It also uses an
actual temporal-holonomy background with an eight-dimensional physical
kernel. All 128 even coefficients of an eight-row source family are
retained: the unsaturated coefficients vanish and the top coefficient
is nonzero. No physical inverse is used for that example.

The shared certificate `axial_mass_verification.json` records 461
finite residual checks, three exact symbolic exponent identities,
and the separate center-background checks. These are checks of the
executed algebra. The all-volume thermal estimate (8), coefficient
bound (10), and single trajectory (14) are proved analytically above;
the finite certificate does not establish them by extrapolation.
