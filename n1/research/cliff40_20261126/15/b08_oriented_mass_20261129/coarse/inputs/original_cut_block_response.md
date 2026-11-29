# Original-cut Wilson block transport and its unresolved relative error

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
delegated agent `/root/block_bracket_33`.
Issue 149, original Wilson–Majorana B08.3. Scientific input: PR 213,
`066aca08ef3b653ea76d64cfd999979e05a1c9ae`.
This is an application and scope calculation for inherited exact block
identities. It proves no integrated endpoint sign, regular small residual,
or completion increment.

## 1. The block and the physical observable are fixed

Use the increasing-coordinate forest of [exact_blocking.md](inputs/exact_blocking.md),
equations (1)–(6), with all 81 fine sites in every cell and all twelve
spinor/color coordinates at every site. Its original notation is

\[
QQ^\dagger=I,\qquad
L=D_W(m)+Q^\dagger Q,\qquad G=L^{-1},\qquad
D'=3I-3QGQ^\dagger,\qquad
w=3^{-6V_c}\frac{\operatorname{Pf}(CL)}{\operatorname{Pf}(C)}.
\tag{1}
\]

The charge matrix in each expression acts on that expression's full
space. The complete coarse field in the Gaussian formulas below is
the inherited \(\chi\); this Gaussian variable is distinct from the
original composite current called \(\chi\) in the Ward prescription.

For any two original source rows \(F_1,F_2\), retain the inherited
notation of [source_link_derivative.md](inputs/source_link_derivative.md),
equations (1), (3)–(5),

\[
K_{12}=F_1GC^{-1}F_2^T,\qquad
r_1=\sqrt3 F_1GQ^\dagger,\qquad
r_2=\sqrt3 F_2GQ^\dagger,
\]

\[
P_2(U)
=w\left[K_{12}M_0(CD')+M_2(CD';r_1,r_2)\right].
\tag{2}
\]

Here \(M_0\) is the complete oriented coarse Pfaffian and \(M_2\)
is the complete ordered two-source Berezin coefficient. They are
polynomials even when the coarse physical matrix is singular.
The same formula holds for the complete four-by-four matrix of free
spinor outputs. No spinor output is removed.

The original Ward sources are exactly those in
[original_condition.md](inputs/original_condition.md), sections 1–2:

\[
\chi=\sum_a\gamma(F^a)\lambda^a,\qquad
S_0=\sum_a\gamma(F^a)\gamma_0\lambda^a,\qquad
T_0=\sum_{i=1}^3\sum_a\gamma_iF^a_{0i}\lambda^a.
\tag{3}
\]

Their original timeslice sum and centered difference are retained.
The probe is the original \(\chi(0)\), and the sink is respectively
\(\chi_t\), \((S_{0,t+1}-S_{0,t-1})/2\), or
\((T_{0,t+1}-T_{0,t-1})/2\), with

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad \beta_N=4\log N.
\tag{4}
\]

In (3) the original clover has no factor \(1/g\).
[current_and_ward.md](inputs/current_and_ward.md), equations (4)–(5),
separately names \(S_\mu/g\) as the canonically normalized
supersymmetry current. The original B08 readouts in (3) use \(S_\mu\).
That distinction fixes every constant below.

Equation (2) retains the full source exponential
\(-\eta^TFGC^{-1}F^T\eta/2\). Its ordered physical two-field
contraction is the plus \(K_{12}\) in (2), because moving the two
odd source tags to the left introduces the extra sign. The
original separation removes the original Ward contact; it does
not remove the Gaussian fluctuation contraction \(K_{12}\).

## 2. The contact restores the original signed Pfaffian

The complete Pfaffian factorization, equation (8) of the exact block, is

\[
wM_0(CD')
=\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}.
\tag{5}
\]

Consequently, after the remaining coarse field is integrated, the
contact contribution to the normalized original two-source matrix
is exactly

\[
\frac1{Z_m}\int dU\,e^{-S_W/g_N^2}
\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)}
F_1GC^{-1}F_2^T.
\tag{6}
\]

Every original gauge link is integrated. The original Wilson
plaquettes and the full Pfaffian remain. Formula (6) is smooth
through an unlifted physical kernel because only \(G=L^{-1}\)
is inverted. The positivity of the lifted scalar \(w\) does not
replace the signed physical Pfaffian in (6).

The other term is precisely

\[
\frac1{Z_m}\int dU\,e^{-S_W/g_N^2}
wM_2(CD';r_1,r_2).
\tag{7}
\]

Equations (6) and (7) add to the exact original current coefficient.
They are also unchanged if the full gauge integral is written
as its exact Haar disintegration over coarse and fine links.
In that form all generated gauge and retained-fermion interactions
remain inside the same integral.

The original scalar readouts apply
\(\ell_1(\mathcal G)=\operatorname{tr}(C\mathcal G)\) and
\(\ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G)\)
to this full output matrix. Products in the physical numerator
and determinant are still products of separately integrated
amplitudes:

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2-
              \widehat c_2\widehat\tau_1.
\tag{8}
\]

Blocking does not identify the two gauge histories in either product.

## 3. What the inherited locality theorem gives at the actual cut

The clover convention is

\[
F_{\mu\nu}=\frac18\sum_{\text{four clover leaves}}
(U_p-U_p^{-1}),\qquad T_a=-i\sigma_a/2.
\]

Each compact difference has norm at most two. Therefore

\[
\|F_{\mu\nu}\|\le1,\qquad
\left(\sum_a|F_{\mu\nu}^a|^2\right)^{1/2}
=2\|F_{\mu\nu}\|\le2.
\tag{9}
\]

The norm in the second expression is the norm of the entire adjoint
color vector. This equality follows from the two eigenvalues of
\(-i\sum_a F^a\sigma_a/2\), and does not select a color direction.

Every Euclidean Clifford product in (3) has operator norm one.
The full local source rows consequently obey

\[
\|\chi(x)\text{ as a row}\|\le6\cdot2=12,\qquad
\|S_0(x)\text{ as a row}\|\le12,\qquad
\|T_0(x)\text{ as a row}\|\le3\cdot2=6.
\tag{10}
\]

The rows at distinct sites have disjoint input supports. For their
spatial sum, multiplying the full row by its adjoint sums the
positive local row squares; the squared norm is at most the sum
of their squared bounds. The centered sink uses two distinct
timeslices with coefficients \(1/2\) and \(-1/2\). Thus its full
row norms are respectively

\[
12N^{3/2},\qquad
\left(\frac{144N^3+144N^3}{4}\right)^{1/2}
=6\sqrt2\,N^{3/2},\qquad
\left(\frac{36N^3+36N^3}{4}\right)^{1/2}
=3\sqrt2\,N^{3/2}.
\tag{11}
\]

The probe norm is at most twelve.

[fine_gap.md](inputs/fine_gap.md), equations (12), (16)–(17),
already proves, for the complete lifted covariance,

\[
M=2592,\qquad \lambda=\frac1{512M},\qquad
\|\mathbf1_A G\mathbf1_B\|
\le4M e^{-\lambda\operatorname{dist}(A,B)}.
\tag{12}
\]

The set multipliers in that inherited operator inequality only
localize the estimate; the original field integral stays complete.
The covariance in (12) is \(L^{-1}\), not \(D_W^{-1}\).

For the original \(\chi_t\) sink, the site distance to the probe
is \(t\). For either centered sink the minimum site distance is
\(t-1\). A clover's gauge links occupy adjacent slices, but its
gluino row remains at the indicated sink site. Their gauge
dependence is bounded in (9), not deleted. This distinguishes
the site distance in (12) from the support of the coefficient
as a function of gauge links. No temporal seam is crossed by
either centered sink for (4); the full thermal continuation
is already included in \(G\).

For a four-by-four matrix, each original trace functional has
absolute value at most four times its operator norm. Multiplying
(10)–(12) therefore gives the following bounds on the *integrated
contact contribution alone*:

| Original readout | Absolute contact bound |
|---|---|
| \(c_i(t)\) | \(\displaystyle \frac{Z_{\rm abs}(m)}{Z_m}\,2304M N^{3/2}e^{-\lambda t}\) |
| \(s_i(t)\) | \(\displaystyle \frac{Z_{\rm abs}(m)}{Z_m}\,1152\sqrt2 M N^{3/2}e^{-\lambda(t-1)}\) |
| \(\tau_i(t)\) | \(\displaystyle \frac{Z_{\rm abs}(m)}{Z_m}\,576\sqrt2 M N^{3/2}e^{-\lambda(t-1)}\) |

Here \(Z_{\rm abs}(m)\) is the inherited notation for the integral
of the absolute original oriented vacuum Pfaffian, with the same
Wilson gauge weight. It occurs only in this upper bound. Equations
(6)–(8) continue to use the original signed integral and \(Z_m\).
The complete non-Gaussian contribution (7) has not been omitted
or estimated by (12).

These constants merely specialize the inherited full covariance
theorem to the original sources. They are not a new physical
endpoint certificate or a replacement for a correlated central
calculation.

## 4. Complete mass response in the block representation

At each fixed \(N\), the prescribed \(\beta_N\) is held fixed
while \(m\) varies. All original source rows in (3) are independent
of \(m\). Differentiate every factor in the inherited block:

\[
\partial_mG=-G^2,\qquad
\partial_mD'=3QG^2Q^\dagger,\qquad
\partial_mw=\frac12w\,\operatorname{Tr}G,
\]

\[
\partial_mK_{12}=-F_1G^2C^{-1}F_2^T,\qquad
\partial_mr_1=-\sqrt3 F_1G^2Q^\dagger,\qquad
\partial_mr_2=-\sqrt3 F_2G^2Q^\dagger.
\tag{13}
\]

The trace here runs over the entire original fine Majorana space.
It is distinct from the four-spinor trace in \(\ell_i\).
Keeping the displayed order of the odd mean rows gives the full
derivative before gauge integration:

\[
\begin{aligned}
\partial_mP_2(U)
={}&w\int d_C\chi\,e^{-\chi^TCD'\chi/2}
\Bigg[
\left(\frac12\operatorname{Tr}G
-\frac32\chi^TCQG^2Q^\dagger\chi\right)
\left(K_{12}+(r_1\chi)(r_2\chi)\right)\\
&\qquad-F_1G^2C^{-1}F_2^T
-\sqrt3(F_1G^2Q^\dagger\chi)(r_2\chi)
-\sqrt3(r_1\chi)(F_2G^2Q^\dagger\chi)
\Bigg].
\end{aligned}
\tag{14}
\]

This is a specialization of the complete differentiated source
identity, not an additional independent existence theorem.
It includes the lifted Pfaffian trace, the complete retained
quadratic response, the fluctuation contraction, and both source
placements. Expanding the terminating exponential retains all
zero-, two-, and four-source coarse minors.

For the normalized integrated coefficient one must still subtract

\[
\frac{1}{Z_m^2}
\left(\int dU\,e^{-S_W/g_N^2}P_2(U)\right)\partial_mZ_m.
\tag{15}
\]

The derivative \(\partial_mZ_m\) is the complete source-free
version of (14). Equations (14)–(15) are the original connected
mass response. Inserting the same formulas in each separately
integrated factor of (8) keeps both physical gauge histories.
No sign follows from any one term of (14).

The full Wilson breaking in the original Ward identity, including
its cubic term and mass insertions, is retained by the same exact
terminating source functional. The calculation here concerns
the unchanged linear readouts \(c_i,s_i,\tau_i\); it does not
replace the breaking by a bare coarse mass.

## 5. The missing physical comparison

At the prescribed trajectory the contact bound has exponential
decay in \(N\), multiplied by the original absolute-to-signed
partition ratio. This is an absolute error estimate. For a
comparison measured against the actual full \(c_2(N/3;m)\),
one would still have to control, at the masses used by that
comparison, a quantity of the form

\[
\frac{Z_{\rm abs}(m)}{Z_m}
\frac{2304\cdot2592\,N^{3/2}
\exp[-(N/3-1)/(512\cdot2592)]}
{c_2(N/3;m)}.
\tag{16}
\]

A method using another error normalization must supply its actual
full signal instead. Strict positivity of a finite-cutoff signal
does not give a useful rate for (16). Even a proved bound on
\(Z_{\rm abs}/Z_m\) would leave this missing signal comparison.
The transformed mean contribution (7), the complete response
(14)–(15), and the orientation of (8) also remain to be controlled.

The existing [complete-current normalization](inputs/complete_current_absolute_normalization.md),
equation (13), does give the actual signed-cap lower bound

\[
c_2(N/3;m,4\log N)
\ge N^{-3}
\exp\{-N^4[2240+64\log(4\log N)]\}.
\tag{17}
\]

Dividing the common contact upper bound in (16) by this lower bound
gives the available relative upper budget

\[
\frac{Z_{\rm abs}(m)}{Z_m}\,2304\cdot2592\,N^{9/2}
\exp\!\left\{
N^4[2240+64\log(4\log N)]
-\frac{N/3-1}{512\cdot2592}\right\}.
\tag{18}
\]

Since \(Z_{\rm abs}/Z_m\ge1\), \(4\log N>1\), and
\((N/3-1)/(512\cdot2592)\le N^4\) on (4), the expression (18)
is at least

\[
2304\cdot2592\,e^{2239N^4}.
\tag{19}
\]

This is growth of the *available upper budget*, not a lower bound
on the actual error, and not a no-go theorem for blocking. It
shows exactly why these inherited two estimates do not certify a
small error relative to the original separated-current signal.
A stronger correlated comparison may still succeed.

No value of (16), no signed value of \(P\) at either endpoint,
and no determinant exclusion on a candidate interval has been
obtained here. The exact local extracted mass \(3m/(1+m)\)
from the separate recentering identity is not the Ward mass
\(P/\widehat\delta\).

Therefore this block calculation does not yet establish masses
satisfying

\[
|m_N|\le1/2592,\qquad
g_N^2=1/\log N,\qquad
\delta_N(m_N)\ne0,\qquad
N\mathfrak m_N(m_N)\longrightarrow0.
\]

There is no finite-volume integral evaluation in this note and
no new asymptotic family claim. The ledger and acceptance
criteria remain unchanged.

