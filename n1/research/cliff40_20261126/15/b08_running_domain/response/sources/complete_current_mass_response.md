# Complete interacting current mass response with explicit finite-volume bounds

26 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_connected_mass`.  
Issue149 / original Wilson B08, under Issues104 and15. Scientific parent:
`7dba9ad120ce6151420eb2d4e7b653d873c5bbac`, PR166. Exact imported commits,
paths and bytes are recorded in `source_registry.json`.

**Result.** The complete first mass marks of the original spatially summed
current columns have an explicit bound after full physical integration.
This supplies a finite-volume bound for the positive first-mark quantities
in the earlier connected-response theorem. It differentiates every source
kernel, every intervening transfer factor and the original normalization.
Its constants have an explicit exponential cost in spatial volume. It
does not prove the uniform connected susceptibility, determinant margin,
Ward-mass slope or interacting trajectory required by original B08.

Throughout, the mass derivative is at fixed bare coupling. Work on the
original periodic spatial lattice with side N, temporal period N,
\(\beta=4/g^2>0\), \(|m|\le1/2592\), and \(5\le t\le N-5\).
The prescribed \(t=N/3\) is included whenever
\(3\mid N\), \(N\ge15\). The density-factor estimates and their
differentiability hold on the larger open domain \(m>-1\); the current
and connected Ward identities are used on their pinned common signed
cap. Every compact link, original Majorana coordinate,
spinor output, color and thermal state is retained. No physical excitation
gap or decay of physical correlations is assumed.

## 1. An exact representation in which the full mass mark is bounded

Use the existing canonical density and polar factor from
[the complete source theorem](sources/pairing_independent_source_bound.md):

\[
\begin{aligned}
B_m&=(1+m)I+W_s,\qquad 0\le W_s\le6I,\\
E&=\exp[-c^TA_{\rm can}c/2],\\
G&=\det B_m\,\Gamma(B_m^{-1}),\\
F_m^{\rm can}&=EGE^\dagger,\qquad
U=(F_m^{\rm can})^{-1/2}EG^{1/2}.
\end{aligned}                                                     \tag{1}
\]

Here c is the entire column of \(6N^3\) canonical annihilators and Gamma
contains every occupation degree. The matrix \(A_{\rm can}\) is independent
of m. The existing U is unitary, gauge equivariant and acts on the full
physical Hilbert space. The published density-centered transfer is
\(T=(vF_m^{\rm can})^{1/2}K(vF_m^{\rm can})^{1/2}\). Its exact conjugate is

\[
U^\dagger TU
=G^{1/2}E^\dagger v^{1/2}K v^{1/2}EG^{1/2},\qquad
\operatorname{Tr}_{\rm physical}(U^\dagger TU)^s=Z_s.
\tag{2}
\]

For every positive integer s, \(Z_s\) in this note uses the same spatial
lattice with \(N^3\) sites and the same beta and mass; only the exponent
of the full transfer changes. The target observables continue to have
the original temporal period N.

Uniform mass obeys \(\partial_mB_m=I\). Thus B and its derivative commute,
and differentiation in every exterior degree gives

\[
\begin{aligned}
\partial_m(EG^{1/2})
&=\frac12EG^{1/2}
 \left[\operatorname{tr}_{\rm one\ particle}(B_m^{-1})I
             -c^\dagger B_m^{-1}c\right],\\
0\le\operatorname{tr}_{\rm one\ particle}(B_m^{-1})I
             -c^\dagger B_m^{-1}c
&\le\frac{6N^3}{1+m}I.
\end{aligned}                                                     \tag{3}
\]

The bracket is the sum of the full unoccupied one-particle number
operators weighted by the eigenvalues of \(B_m^{-1}\). Every occupied
and unoccupied degree is present. In particular (3) does not use the
minimum eigenvalue of the full Fock density. It is an identity for the
nonpositive factor \(EG^{1/2}\), not a frozen-polar approximation to the
positive square root of F.

Using (3) on both sides of (2) gives

\[
\begin{aligned}
\partial_m(U^\dagger TU)
={}&\frac12
 \left[\operatorname{tr}_{\rm one\ particle}(B_m^{-1})I
             -c^\dagger B_m^{-1}c\right](U^\dagger TU)\\
&+\frac12(U^\dagger TU)
 \left[\operatorname{tr}_{\rm one\ particle}(B_m^{-1})I
             -c^\dagger B_m^{-1}c\right].
\end{aligned}                                                     \tag{4}
\]

All derivatives of U are included through the exact right side of (2).
No positive order assertion for (4) is needed. In particular an
anticommutator of two positive operators need not be positive.

The scalar subtraction used below is fixed by

\[
\left\|
\frac12\left[\operatorname{tr}_{\rm one\ particle}(B_m^{-1})I
             -c^\dagger B_m^{-1}c\right]
-\frac{3N^3}{2(1+m)}I
\right\|\le\frac{3N^3}{2(1+m)}.
\tag{5}
\]

It removes a common scalar derivative only. The corresponding common
rescaling is \(T\mapsto(1+m)^{-3N^3}T\). The original normalized physical
amplitudes and determinant ratios are unchanged by this scalar identity.

## 2. All integer half-factors, without a physical inverse

The bracketed powers below are exact factors of the complete transfer:

\[
\begin{aligned}
(U^\dagger TU)^{[2k]}&=(U^\dagger TU)^k,\\
(U^\dagger TU)^{[2k+1]}
&=(U^\dagger TU)^kG^{1/2}E^\dagger v^{1/2}K^{1/2},\\
(U^\dagger TU)^{[n]}
\left[(U^\dagger TU)^{[n]}\right]^\dagger
&=(U^\dagger TU)^n.
\end{aligned}                                                     \tag{6}
\]

This includes odd n and every kinetic character. Differentiate the
entire finite ordered product, using (3)--(5). A power with n half-steps
has n centered marks, each with operator norm at most
\(3N^3/[2(1+m)]\). For \(1\le p<\infty\), the Schatten norm is
\(\|A\|_p=(\operatorname{Tr}|A|^p)^{1/p}\); at \(p=\infty\) it is
the operator norm. Schatten Holder applied to nonnegative transfer
powers proves, whenever the displayed Schatten norms are finite,

\[
\boxed{\left\|
\partial_m(U^\dagger TU)^{[n]}
-\frac{3nN^3}{2(1+m)}(U^\dagger TU)^{[n]}
\right\|_p
\le\frac{3nN^3}{2(1+m)}\|T^{n/2}\|_p.}
\tag{7}
\]

For example, an interior mark in an even power is a product
\((U^\dagger TU)^j\), the bounded centered bracket (5), and
\((U^\dagger TU)^{k-j}\). Holder with reciprocal exponents
\(j/(kp)\) and \((k-j)/(kp)\) bounds it by the right side for one
mark. In an odd power, the last factor in (6) has singular values
identical to those of \(T^{1/2}\); its derivative is the bracket in
(3), divided by two, on its left. The same argument has total power
\(k+1/2\). All other marks come from the full ordered derivative of
\((U^\dagger TU)^k\). There is no derivative of an unbounded physical
inverse and no loss at an accumulation of transfer eigenvalues at zero.

## 3. Complete current strips and a direct source majorant

The four-step source operators and reflected adjoints are precisely
those of [the complete physical strip theorem](sources/full_ward_defect_adjoint.md).
Use together the conjugated transfer (2) and
\(U^\dagger T_\Phi^{(4)}U\), for
\(\Phi=\chi,\partial_0^cS_0,\partial_0^cT_0\).
Their original full source polynomials and all four clover leaves stay
inside the coherent and Haar integration. The endpoint half densities
of a conjugated strip are \(v^{1/2}EG^{1/2}\) and its adjoint; its
three interior density factors are the original full coherent entries.
For chi the gluino lies at the center; for the two centered current
differences it lies at time minus one or plus one. Thus every gluino
row used in (12) is strictly interior to the four-step strip. Clover
gauge links may reach its boundary slices and remain in the complete
coefficient. There is no source-bearing boundary half density in this
application. The complete B0 is handled by its integrated identity (19).

For a coherent monomial, with its original Grassmann sign and creation
order, the entry and its centered mass mark are exactly

\[
\begin{aligned}
F_m^{\rm can}[\psi_I\bar\psi_J]
&=c_I F_m^{\rm can}c_J^\dagger,\\
\partial_mF_m^{\rm can}[\psi_I\bar\psi_J]
-\frac{3N^3}{1+m}F_m^{\rm can}[\psi_I\bar\psi_J]
&=c_I\left(\partial_mF_m^{\rm can}
                    -\frac{3N^3}{1+m}F_m^{\rm can}\right)c_J^\dagger.
\end{aligned}                                                     \tag{8}
\]

The original canonical-to-hopping field factors, coherent source
factors and oriented Berezin Jacobian have already canceled
coefficientwise in (8), exactly as in Section1 of the pinned physical
response theorem. This cancellation precedes mass differentiation
and includes every coincident degree. No residual derivative of a
hopping normalization is omitted.

The notation in (8) denotes every ordered annihilation word and its
specified creation word, as in the imported coherent theorem. The
local-relative-density bound, summed over all spatial sites, gives

\[
\left\|(F_m^{\rm can})^{-1/2}
\left(\partial_mF_m^{\rm can}
                    -\frac{3N^3}{1+m}F_m^{\rm can}\right)
(F_m^{\rm can})^{-1/2}\right\|
\le\frac{3N^3}{1+m}.
\tag{9}
\]

Consequently every complete degree-r Majorana coefficient has the
source bound \((2/(1+m))^{r/2}\prod_j\|f_j\|_2\), and its centered
middle-density mark has that bound multiplied by \(3N^3/(1+m)\).
This follows by applying the half-conjugated annihilator bound to
both sides of (8), before summing all coherent half choices. It applies
to every degree, including cubic and saturated coefficients, with all
coincident contacts. A product of individually mapped coincident fields
would not satisfy the identity (8).

Here is a fully numerical majorant for the currents used in the
determinant. For each plane the original clover satisfies

\[
\|F_{\mu\nu}\|_{\mathbf2}
\le\frac18\sum_{p=1}^4\|U_p-U_p^{-1}\|_{\mathbf2}\le1,
\qquad
\left(\sum_a|F_{\mu\nu}^a|^2\right)^{1/2}\le2.
\tag{10}
\]

The second inequality uses exactly \(T_a=-i\sigma_a/2\).
There are six antisymmetric planes, and
\(\|\gamma^{\mu\nu}\|=\|\gamma_0\|=1\). Thus the full row map of
\(\gamma(F^a)\lambda^a\) or
\(\gamma(F^a)\gamma_0\lambda^a\) has operator norm at most12 and
Hilbert--Schmidt norm at most24. More explicitly, each of its four
output spinor rows has Euclidean norm at most12, uniformly in the
complete compact history. After spatial summation each such row has
norm at most \(12N^{3/2}\). Apply the operator-valued Schur estimate
separately to each row and then sum the four squared operator bounds:
\(\sqrt{4(12N^{3/2})^2}=24N^{3/2}\). This does not interchange an
uncontrolled spinor sum with a compact-history supremum.
The exact identity \(2T_0=\gamma_0\chi-S_0\) gives the same bound for
T0. The centered difference has two translations with absolute
coefficients \(1/2,1/2\), so it preserves this majorant.

For the full density, \(\|A_{\rm can}\|\le3\) and there are
\(6N^3\) complex modes. The complete pairing quadratic has norm at most
\(9N^3\), by the sum of all its skew singular-pair norms. Therefore

\[
\|E\|\le e^{9N^3},\qquad
\|G\|\le(7+m)^{6N^3},\qquad
\|F_m^{\rm can}\|\le e^{18N^3}(7+m)^{6N^3}.
\tag{11}
\]

Only upper norms occur in (11). No smallest Fock eigenvalue is used.
The original spatial weights obey \(0<v\le1\), the Wilson convolution
kernel obeys \(0<k\le1\), and every Haar integral is normalized.
The operator-valued Schur bound on the complete four-step kernel,
with its two half densities and three full interior densities, now gives

\[
\boxed{\begin{aligned}
\left(\sum_a\|U^\dagger T_{\Phi_a}^{(4)}U\|^2\right)^{1/2}
&\le24\sqrt{\frac{2N^3}{1+m}}\,
 e^{72N^3}(7+m)^{24N^3},\\
\left(\sum_a\left\|
 \partial_m(U^\dagger T_{\Phi_a}^{(4)}U)
 -\frac{12N^3}{1+m}U^\dagger T_{\Phi_a}^{(4)}U
\right\|^2\right)^{1/2}
&\le\frac{12N^3}{1+m}\,
24\sqrt{\frac{2N^3}{1+m}}\,
 e^{72N^3}(7+m)^{24N^3}.
\end{aligned}}                                                   \tag{12}
\]

For the second line the two endpoint marks cost
\(3N^3/[2(1+m)]\) each by (5). Each of the three full interior
marks costs \(3N^3/(1+m)\) by (9), including a source-bearing
interior density. Their exact sum is \(12N^3/(1+m)\).
The bare current coefficients have no explicit mass derivative.
Gauge coefficients depending on several slices cause no omission:
the Schur estimate takes their full compact-history row norm before
integrating. It does not apply a slice-local normalized source theorem
to an uncontrolled joint gauge spectator. The final thermal trace
continues to be over the original physical Hilbert space.

## 4. A bound on the complete interacting first-mark column

Use the full spinor column of the earlier response theorem, now with
the exact factors (6) and the conjugated source kernel:

\[
[\Phi]_{t,\chi}=
\frac{
 \left[(U^\dagger TU)^{[t-4]}\right]^\dagger
 (U^\dagger T_\Phi^{(4)}U)
 (U^\dagger TU)^{[N-t-4]}}
 {\sqrt{N^3Z_Nc_2}}.
\tag{13}
\]

The real Hilbert--Schmidt inner product includes all complex matrix
coordinates and all four spinor outputs. Its full value Gram is exactly
the previous one:

\[
\begin{aligned}
\langle[\chi],[\chi]\rangle&=1,&
\langle[\chi],\gamma_0[\chi]\rangle&=c_1/c_2,\\
\langle[\Phi],[\Phi]\rangle
&=\ell_2(\mathcal G^{\Phi,\Phi})/c_2,&
\langle[\chi],[\Phi]\rangle
&=\ell_2(\mathcal G^{\Phi,\chi})/c_2.
\end{aligned}                                                     \tag{14}
\]

Equation (13) is another exact Gram realization of the same amplitudes.
Its differentiated Gram is computed in this realization; it is not
declared equal to a Gram obtained by incorrectly holding U fixed.

In this section, the numerator in (13) means precisely the displayed
complete spinor column. Holder, (7) and (12) prove

\[
\boxed{\begin{aligned}
&\left\|\partial_m\bigl(\text{numerator of }[\Phi]_{t,\chi}\bigr)
-\frac{3N^4}{2(1+m)}
             \bigl(\text{numerator of }[\Phi]_{t,\chi}\bigr)
\right\|_2\\
&\qquad\le\frac{3N^4}{2(1+m)}\,
24\sqrt{\frac{2N^3}{1+m}}\,
e^{72N^3}(7+m)^{24N^3}\sqrt{Z_{N-8}}.
\end{aligned}}                                                   \tag{15}
\]

The two outer factors contain \(N-8\) half-steps. Their centered
derivative price is \(3(N-8)N^3/[2(1+m)]\). The complete source mark
price in (12) is \(12N^3/(1+m)\). Their sum is exactly the coefficient
\(3N^4/[2(1+m)]\) in (15). The total nonnegative thermal power in
every Holder estimate is \((N-8)/2\), explaining exactly
\(Z_{N-8}\), with no short-time denominator assumed bounded.

The squared denominator in (13) is the squared norm of the full chi
numerator. Differentiating that norm cancels the common scalar in
(15). The full real squared norm of the normalized chi derivative is
the centered squared norm divided by \(N^3Z_Nc_2\), minus the square
of its real radial pairing divided by \((N^3Z_Nc_2)^2\). Keeping that
nonnegative Gram identity gives

\[
\boxed{\begin{aligned}
\|\partial_m[\chi]\|
&\le
\frac{36\sqrt2\,N^4}{(1+m)^{3/2}\sqrt{c_2}}
 e^{72N^3}(7+m)^{24N^3}
 \sqrt{\frac{Z_{N-8}}{Z_N}},\\
\|\partial_m[\Phi]\|
&\le
\frac{36\sqrt2\,N^4}{(1+m)^{3/2}\sqrt{c_2}}
 e^{72N^3}(7+m)^{24N^3}
 \sqrt{\frac{Z_{N-8}}{Z_N}}
 \left[1+\sqrt{\frac{\ell_2(\mathcal G^{\Phi,\Phi})}{c_2}}\right].
\end{aligned}}                                                   \tag{16}
\]

These are bounds on the complete current first marks, not merely on
the explicit derivative of the polar source map or on a fixed bounded
test of the normalized thermal state. They hold whenever \(c_2>0\),
which is already necessary on the original nonzero-determinant domain.

## 5. The connected determinant response

The original two-copy real Gram identities of
[the physical response theorem](sources/physical_connected_first_response.md)
hold with (13). First differentiate the two complete antisymmetric
tensor products, retaining their mixed terms. The bounds (16), the
triangle inequality and the exact Clifford Gram then give

\[
\begin{aligned}
\left[\frac12\left\|\partial_m
([\chi]\otimes[\Phi]-[\Phi]\otimes[\chi])\right\|^2\right]^{1/2}
&\le
\sqrt2\left[\|\partial_m[\chi]\|\,\|[\Phi]\|
                         +\|\partial_m[\Phi]\|\right],\\
\left[\frac12\left\|\partial_m
([\chi]\otimes\gamma_0[\chi]
 -\gamma_0[\chi]\otimes[\chi])\right\|^2\right]^{1/2}
&\le2\|\partial_m[\chi]\|.
\end{aligned}                                                     \tag{17}
\]

For the second inequality the exact square is
\(2\|\partial_m[\chi]\|^2
-2\langle\partial_m[\chi],\gamma_0[\chi]\rangle^2
-2(c_1/c_2)\langle\partial_m[\chi],\gamma_0\partial_m[\chi]\rangle\).
Use \(|c_1|\le c_2\) only after this expansion. Applying the original
connected response inequality yields the quantitative result

\[
\boxed{\begin{aligned}
&\left|\partial_m
\frac{c_1\ell_2(\mathcal G^{\Phi,\chi})
      -c_2\ell_1(\mathcal G^{\Phi,\chi})}{c_2^2}\right|\\
&\le
\frac{36\sqrt2\,N^4}{(1+m)^{3/2}\sqrt{c_2}}
 e^{72N^3}(7+m)^{24N^3}
 \sqrt{\frac{Z_{N-8}}{Z_N}}\\
&\quad\times\left\{
\sqrt2\left[1+2\sqrt{\frac{\ell_2(\mathcal G^{\Phi,\Phi})}{c_2}}\right]
 \sqrt{\frac{c_2^2-c_1^2}{c_2^2}}
 +2\sqrt{\frac{c_2\ell_2(\mathcal G^{\Phi,\Phi})
 -\ell_2(\mathcal G^{\Phi,\chi})^2}{c_2^2}}
\right\}.
\end{aligned}}                                                   \tag{18}
\]

For \(\Phi=\partial_0^cT_0\), the numerator is exactly
\(c_1\tau_2-c_2\tau_1\). For \(\Phi=\partial_0^cS_0\), it is
\(-(c_1b_2-c_2b_1)\). The latter follows from the complete physical
strip identity

\[
U^\dagger T_{B_0}^{(4)}U
=-U^\dagger T_{\partial_0^cS_0}^{(4)}U
 -mU^\dagger T_\chi^{(4)}U.
\tag{19}
\]

Its derivative contains the additional full chi kernel as well as all
implicit mass marks. Both explicit-mass contributions cancel in the
two-copy determinant exactly. Equation (19) is used only after complete
physical strip integration; it does not replace a coincident bare
polynomial. The original cubic B0 term, its contact terms, and the
two-, four- and six-gluino contributions in its selfcorrelation remain
part of the identity. Thus (18) bounds the actual connected determinant
and connected defect response, retaining the connected subtraction.

## 6. The trace ratio also has a fully explicit, nonuniform bound

Nothing in (15)--(18) assumes that \(Z_{N-8}/Z_N\) is uniform. For
completeness it can be bounded at arbitrary finite beta, mass and N.
Positivity and the complete transfer spectrum give

\[
\frac{Z_{N-8}}{Z_N}
\le\frac{\operatorname{Tr}_{\rm physical}T}{\|T\|^9}.
\tag{20}
\]

Indeed \(Z_{N-8}\le\|T\|^{N-9}\operatorname{Tr}T\) and
\(Z_N\ge\|T\|^N\). This uses the maximum eigenvalue of a positive
compact operator, not a lower bound on physical excitation energies.

The kinetic-centered transfer has the same nonzero spectrum. Test it
on the normalized constant-gauge function with the Fock vacuum. This
test is gauge invariant. In
\(\langle0|EGE^\dagger|0\rangle\), the sum over all occupation
degrees consists of nonnegative quadratic forms because each complete
exterior block of G is positive. Its vacuum term is \(\det B_m\), so

\[
\begin{aligned}
\langle0|F_m^{\rm can}|0\rangle&\ge\det B_m\ge(1+m)^{6N^3},\\
v&\ge e^{-6\beta N^3},\\
\left[\int_{SU(2)}e^{-\beta(1-\frac12\operatorname{tr}U)}\,dU\right]^{3N^3}
&\ge e^{-6\beta N^3},\\
\|T\|&\ge e^{-12\beta N^3}(1+m)^{6N^3}.
\end{aligned}                                                     \tag{21}
\]

This is a variational inequality for the unchanged full operator; no
state is removed from any trace. The Wilson kinetic kernel has diagonal
value one. Its trace on the full gauge space is therefore one, and
the complete Fock dimension is \(2^{6N^3}\). Positivity and (11) give

\[
\operatorname{Tr}_{\rm physical}T
\le2^{6N^3}e^{18N^3}(7+m)^{6N^3}.
\tag{22}
\]

The full-space trace is used only for this absolute upper bound, not
as a different normalized ensemble. Equations (20)--(22) imply

\[
\boxed{
e^{72N^3}(7+m)^{24N^3}
\sqrt{\frac{Z_{N-8}}{Z_N}}
\le
\frac{2^{3N^3}e^{(81+54\beta)N^3}(7+m)^{27N^3}}
 {(1+m)^{27N^3}}.}
\tag{23}
\]

Substituting (23) in (16) or (18) gives a completely explicit
finite-volume coefficient. It uses no assumed partition floor and
no smallest-Fock-eigenvalue estimate. Its exponential spatial-volume
cost is stated rather than hidden in an unspecified constant.

## 7. What remains open, and why a relative shortcut is false

The [earlier force packet](sources/interacting_time_smoothing.md) gives an exact finite counterexample to the
claim that \(0\le T'\le T\) alone bounds a differentiated positive
source correlator by its own value. With every state of the displayed
two-state auxiliary matrix retained,

\[
T=\begin{pmatrix}1&0\\0&1/4\end{pmatrix},\quad
T'=\begin{pmatrix}1/2&1/4\\1/4&1/8\end{pmatrix},\quad
A=\begin{pmatrix}0&1\\1&-1024\end{pmatrix},
\]
\[
\operatorname{Tr}(T^{10}AT^4A)=\frac{8193}{1048576},\qquad
\partial\operatorname{Tr}(T^{10}AT^4A)
=-\frac{2739529}{1048576}.
\tag{24}
\]

Thus the absolute derivative is larger than fourteen times the value.
The complete parity-graded four-state embedding doubles both numbers.
This is an auxiliary matrix counterexample, not a Wilson counterexample.
Equations (15)--(18) do not make the invalid relative inference: they
use a complete source majorant and display the short-period thermal
cost and original signal normalization explicitly.

The result supplies actual interacting first-mark estimates at each
finite regulator. It does not establish that the right side of (18)
is small on the proposed joint ultraviolet trajectory. Improving the
exponential strip and trace bounds at the physical current signal scale,
and establishing the original determinant margin, endpoint signs,
Ward-mass slope and admitted trajectory domain, remain necessary.
This is a fixed-bare-coupling mass result. A fixed-output-coupling
derivative also contains the complete coupling derivative; no estimate
of that additional term is supplied here.

## 8. Verification and attribution

The accompanying verifier checks the nonpositive density-factor mass
identity, complete coherent contact ordering and all occupation degrees
in its six-mode fixture; exact ordered thermal derivatives, scalar
normalization cancellation, first-mark Gram bounds in its declared
finite source fixture; and the exact counterexample (24). Finite
matrix tests do not replace the analytic Holder and Schur estimates
on the full gauge and physical Hilbert spaces. The certificate reports
the executed scope and imported byte pins. Separate internal AI review
is required; no external human refereeing or formal verification is
claimed.
