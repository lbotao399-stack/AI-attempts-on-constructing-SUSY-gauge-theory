# Complete marked-source amplitudes and strict further variance reduction

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/staple_tensor_extension`.
Input PR #232, `836b6f54e8a21c5478d0f681924a3e88bb29420b`,
tree `ed039a5f4a882427ef795901318e3c2a57ae36ca`.
Task `cliff40-15`, original Wilson–Majorana B08.3.

This calculation sums the remaining selected marked center signs inside
the complete source amplitude. It evaluates the original Wilson
hyperbolic sine exactly, retains every original source coefficient, and
removes the remaining selected-sign variance. The first electric error
diagonal is strictly reduced at every admitted period and mass, even
after the preceding vacuum sums and two-slice pairing. This strict
statement concerns the actual complete source polynomial. No physical
electric signed center, current-relative margin or numerator endpoint
is numerically evaluated.

## 1. Original complete amplitudes and sign geometry

Retain

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\qquad\beta_N=4\log N,\qquad J=\lceil64\log N\rceil-2.
\tag{1}
\]

The selected temporal links, `vac` and `mark` factors, center signs
\(\varepsilon_e\), complete group coefficients
\(\widehat\tau_{i;e f}\), and normalized sign sums have their exact
meanings in the [pinned complete contraction](../../b08_bv_electric_origin_20261129/contractions/complete_electric_center_contraction.md),
equations (2)--(9). The marked sink edges occupy cuts
\(t-2,t-1,t,t+1\); the two marked probe edges start at spatial origin
and times \(N-1,0\). There are \(N^4/3\) selected edges, no original
plaquette contains two, and

\[
\widehat\tau_i(\varepsilon U,m)
=\sum_{e,f}\widehat\tau_{i;e f}(U,m)\,
\varepsilon_e\varepsilon_f,
\qquad \varepsilon_\varnothing=1.
\tag{2}
\]

The index \(e\) ranges over the \(4N^3/3\) sink edges and the empty
label; \(f\) ranges over the two probe edges and the empty label.
Every coefficient in (2) contains its full original signed clover
contraction, spinor indices and complementary Pfaffian polynomial.
No value is assigned to those coefficients. The centered difference
keeps both coefficients \(-1/2,+1/2\).

Exactly the same grouping applies separately to each of the six
original readouts \(\widehat c_1,\widehat c_2,\widehat s_1,
\widehat s_2,\widehat\tau_1,\widehat\tau_2\); the coefficients are
always those of that readout. Unused groups have their actual zero
coefficients. The partition Pfaffian is invariant under every selected
sign. All these statements hold on singular fermion charts because
they concern the entire complementary Pfaffian polynomial.

For later products, a label set never includes the empty label. A
product over an empty set equals one. The existing six-plaquette star
factors are \(w_h(\varepsilon_h)\) and \(w_{J,h}(\varepsilon_h)\).
An `unselected plaquette` below means a plaquette meeting no selected
edge. There are exactly \(4N^4\) such plaquettes. All their factors
remain in \(w_{\mathrm{unselected}}\) or
\(w_{J,\mathrm{unselected}}\).

## 2. Every selected sign summed with the full source

For either the full weight or the finite character weight, the complete
signed conditional amplitude is obtained by the same formula:

\[
\boxed{\begin{aligned}
\left\langle w\widehat\tau_i\right\rangle_\varepsilon
={}&w_{\mathrm{unselected}}
\sum_{e,f}\widehat\tau_{i;e f}
\prod_{h\in\{e,f\}\setminus\{\varnothing\}}
\frac{w_h(1)-w_h(-1)}2
\prod_{h\notin\{e,f\}}
\frac{w_h(1)+w_h(-1)}2.
\end{aligned}}
\tag{3}
\]

Every product over \(h\) in this manuscript runs over the original
selected temporal links. Replacing every displayed scalar weight by
its existing finite character counterpart gives
\(\langle w_J\widehat\tau_i\rangle_\varepsilon\), with the same
source coefficients. Formula (3) gives all six original readout
amplitudes by inserting their own complete grouped readout. For the
partition, only the empty group is present and its coefficient is the
original full Pfaffian.

The two elementary sign sums proving (3) are

\[
\frac12\sum_{\varepsilon_h=\pm1}w_h(\varepsilon_h)
=\frac{w_h(1)+w_h(-1)}2,
\qquad
\frac12\sum_{\varepsilon_h=\pm1}\varepsilon_h w_h(\varepsilon_h)
=\frac{w_h(1)-w_h(-1)}2.
\tag{4}
\]

Tensoring these exact two-entry sums contracts every sign in (2).
The complete fermion coefficients are inside this contraction. They
cannot be taken outside the marked sums as a common unchanged source.

Normalized Haar invariance gives

\[
\widehat\tau_i(m)=\int dU\,
\langle w\widehat\tau_i\rangle_\varepsilon,
\qquad
\widehat\tau_i^{\mathrm{char},J}(m)=\int dU\,
\langle w_J\widehat\tau_i\rangle_\varepsilon.
\tag{5}
\]

The same equalities hold for all six original readouts and the
partition. Their normalizations are unchanged. The integrands in (5)
are constant on the selected center orbits but retain all remaining
original gauge dependence.

## 3. Exact survivor of the full Wilson hyperbolic sine

Use the original two-slice change: negate every spatial link on slices
\(t-1,t+1\). The subscript `pair` denotes the average of an entire
amplitude and its evaluation after that change. Both complete
\(\widehat\tau_i\) reverse sign. The change flips all
\(12N^3\) temporal plaquettes in cuts \(t-2,t-1,t,t+1\).
Of these, exactly \(8N^3\) belong to the selected sink stars and
exactly \(4N^3\) are unselected plaquettes. No probe or vacuum star
is flipped.

In the next formula, `flipped` means this entire original set of
\(12N^3\) plaquettes, and \(x_p=\operatorname{tr}_{\mathbf2}U_p/2\).
The full selected-sign contraction of the paired Wilson amplitude is

\[
\boxed{\begin{aligned}
&\left\langle w\widehat\tau_i\right\rangle_{\varepsilon,\mathrm{pair}}\\
={}&\exp\!\left[-\beta_N\left(4N^4-
\sum_{p\in\mathrm{unselected}\setminus\mathrm{flipped}}x_p\right)\right]\\
&\times\Bigg\{
\sinh\!\left(\beta_N
\sum_{p\in\mathrm{unselected}\cap\mathrm{flipped}}x_p\right)
\sum_f\widehat\tau_{i;\varnothing f}
\prod_{h\in\{f\}\setminus\{\varnothing\}}
\frac{w_h(1)-w_h(-1)}2
\prod_{h\notin\{f\}}
\frac{w_h(1)+w_h(-1)}2\\
&\quad+
\cosh\!\left(\beta_N
\sum_{p\in\mathrm{unselected}\cap\mathrm{flipped}}x_p\right)
\sum_{e\ne\varnothing,f}\widehat\tau_{i;e f}
\prod_{h\in\{e,f\}\setminus\{\varnothing\}}
\frac{w_h(1)-w_h(-1)}2
\prod_{h\notin\{e,f\}}
\frac{w_h(1)+w_h(-1)}2
\Bigg\}.
\end{aligned}}
\tag{6}
\]

Every star factor in (6) includes its original \(e^{-6\beta_N}\).
The prefactor accounts for exactly the remaining \(4N^4\) plaquettes;
the total original constant remains \(e^{-6N^4\beta_N}\).

To verify (6) directly, start from the full original paired integrand

\[
\widehat\tau_i(U,m)
\exp\!\left[-\beta_N\left(6N^4-
\sum_{p\notin\mathrm{flipped}}x_p\right)\right]
\sinh\!\left(\beta_N\sum_{p\in\mathrm{flipped}}x_p\right).
\tag{7}
\]

The two exponential terms in this complete hyperbolic sine acquire
opposite signs on every selected sink star. In a group with empty
sink label, all those signs are averaged evenly; the remaining factor
is the hyperbolic sine in (6). In a group with sink label \(e\), the
single extra factor \(\varepsilon_e\) changes that difference to a
sum and gives the hyperbolic cosine in (6), together with the full
odd star average at \(e\). Probe signs do not belong to the flipped
set. This proves (6) without removing any of the terms in (7).

For the finite weight, define its two displayed factors directly by
their complete products:

\[
\frac12\left[
\prod_{p\in\mathrm{unselected}\cap\mathrm{flipped}}k_J(x_p)
\mp
\prod_{p\in\mathrm{unselected}\cap\mathrm{flipped}}k_J(-x_p)
\right].
\tag{8}
\]

Multiply the first source sum of (6) by the difference in (8), the
second source sum by the sum in (8), and replace all star factors by
their finite counterparts. The common prefactor is the complete
product of \(k_J(x_p)\) over unselected, unflipped plaquettes. This is
exactly \(\langle w_J\widehat\tau_i\rangle_{\varepsilon,\mathrm{pair}}\).
Both entire finite products and all original character labels remain.

Equations (6)--(8) are the exact surviving signed conditional
amplitudes. Their source sums have their original signs. Positivity
of individual even star factors does not determine either source sum
or their remaining Haar integrals.

## 4. Complete vector covariance removed by the marked sums

The `vac,pair` averages are the exact preceding amplitude averages
from the [pinned vacuum calculation](../../b08_bv_electric_origin_20261129/averaging/complete_vacuum_mean_integration.md),
equation (9). All selected signs are `vac` together with `mark`.
These center changes commute with the two-slice change. Therefore

\[
\widehat\tau_i-\widehat\tau_i^{\mathrm{char},J}
=\int dU\,
\left\langle\widehat\tau_i(w-w_J)\right\rangle_{\varepsilon,\mathrm{pair}}.
\tag{9}
\]

The complete error outer product is bounded by

\[
\boxed{\left[
\int dU\,
\left\langle\widehat\tau_i(w-w_J)\right\rangle_{\varepsilon,\mathrm{pair}}
\left\langle\widehat\tau_j(w-w_J)\right\rangle_{\varepsilon,\mathrm{pair}}
\right]_{i,j=1,2}.}
\tag{10}
\]

The preceding matrix uses `vac,pair` in place of
`\(\varepsilon,\mathrm{pair}\)` in both factors. Its exact difference
from (10) is

\[
\boxed{\begin{aligned}
\Bigg[\int dU\,
\Big\langle&
\left(
\langle\widehat\tau_i(w-w_J)\rangle_{\mathrm{vac},\mathrm{pair}}
-\langle\widehat\tau_i(w-w_J)\rangle_{\varepsilon,\mathrm{pair}}
\right)\\
&\times\left(
\langle\widehat\tau_j(w-w_J)\rangle_{\mathrm{vac},\mathrm{pair}}
-\langle\widehat\tau_j(w-w_J)\rangle_{\varepsilon,\mathrm{pair}}
\right)
\Big\rangle_{\mathrm{mark}}
\Bigg]_{i,j=1,2}\succeq0.
\end{aligned}}
\tag{11}
\]

The source remains inside every marked average. In particular, (11)
is not replaced by \(\widehat\tau_i\widehat\tau_j\) times a scalar
weight variance. Expanding (10) or (11) retains the two full/finite
mixed products; their symmetric sum has coefficient \(-2\) on a
diagonal. Every off-diagonal source product remains as well.

For any complete real amplitude, the same square identity shows that
its sign average has the smallest conditional squared norm among
amplitudes with that same sign average. Equality requires constancy
on the entire sign orbit. This is a statement only about the already
specified finite sums; it does not optimize the remaining continuous
gauge integration or the actual-current normalization.

## 5. Strict improvement for the actual first response

### 5.1 A marked sink sign with a nonzero even source part

The [pinned actual-source argument](../../b08_bv_electric_origin_20261129/analytic/complete_electric_center_pairing.md),
Section 5.1, proves that \(\widehat\tau_1(U,m)\) is not identically
zero at every parameter in (1). It uses the complete electric--electric
physical derivative theorem only to disprove an identically zero
polynomial. The physical probe stays the original full \(\chi\).

Choose two distinct selected sink edges. By (2), no source parity
contains both. A nonzero polynomial with this complete parity support
cannot be odd under both signs: each nonzero sign coefficient would
otherwise have to contain both edges. Consequently at least one
selected sink edge has a nonzero even part of the complete
\(\widehat\tau_1\). This conclusion concerns the original polynomial,
not arbitrary assigned source coefficients.

Fix that edge. Its staple vector is independent of its own link and
is nonzero on an open dense set of remaining gauge fields: at the
identity it has length \(6\beta_N>0\), and its vanishing is a proper
real-analytic condition. The nonzero even source part is also
real analytic. Thus remaining fields can be chosen so that the
staple vector is nonzero and that entire even source polynomial,
as a function of the selected link, is nonzero.

### 5.2 The full paired remainder cannot be even in that sign

Fix the other original links and the mass. The notation
\(\widehat\tau_1(q)\) below keeps their values fixed in the same
complete source polynomial. Its degree in the original link quaternion
is at most thirteen, by the pinned complete-source degree bound.
Its even part \(\widehat\tau_1(q)+\widehat\tau_1(-q)\) is nonzero
on the original unit sphere.

No other selected star or unselected plaquette contains this link.
Thus all the vacuum means, and all other scalar factors, are
independent of \(q\). As inherited, \(w_{\mathrm{mark}}\) contains
every unselected plaquette factor and every marked selected star.
Thus \(w_{\mathrm{mark}\setminus e}\) below retains all those
unselected plaquette factors and removes only this one complete star;
it is strictly positive. An evaluation bar denotes the value after
the original two-slice change; the bracketed pair average includes
both original and transformed values. The exact odd part of the
entire `vac,pair` error amplitude
under \(q\mapsto-q\) is

\[
\begin{aligned}
\frac{e^{-6\beta_N}\langle w_{\mathrm{vac}}\rangle_{\mathrm{vac}}}{4}
\Big[&
\{w_{\mathrm{mark}\setminus e}\widehat\tau_1(q)
+\left.w_{\mathrm{mark}\setminus e}\right|_{\mathrm{pair}}
 \widehat\tau_1(-q)\}e^{v\cdot q}\\
-&\{\left.w_{\mathrm{mark}\setminus e}\right|_{\mathrm{pair}}
 \widehat\tau_1(q)+w_{\mathrm{mark}\setminus e}\widehat\tau_1(-q)\}
 e^{-v\cdot q}\Big]\\
-\frac{\langle w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}}{4}
\Big\{&\widehat\tau_1(q)
 [w_{J,\mathrm{mark}}(q)-\left.w_{J,\mathrm{mark}}(q)\right|_{\mathrm{pair}}]\\
-&\widehat\tau_1(-q)
 [w_{J,\mathrm{mark}}(-q)-\left.w_{J,\mathrm{mark}}(-q)\right|_{\mathrm{pair}}]
\Big\}.
\end{aligned}
\tag{12}
\]

The sum of the two exponential coefficients inside the first bracket is

\[
\left(w_{\mathrm{mark}\setminus e}
+\left.w_{\mathrm{mark}\setminus e}\right|_{\mathrm{pair}}\right)
\{\widehat\tau_1(q)+\widehat\tau_1(-q)\},
\]

which is nonzero. The entire second bracket of (12) is a polynomial
of degree at most \(6J+13\), including both paired signs and every
retained character coefficient.

To prove that (12) cannot vanish identically, take a great circle on
the original unit-quaternion sphere containing the direction of
\(v\) and a point where
\(\widehat\tau_1(q)+\widehat\tau_1(-q)\ne0\). With its usual complex
circle coordinate \(z\), the restrictions of all polynomial
coefficients are finite Laurent polynomials, and

\[
v\cdot q=\frac{|v|}{2}(z+z^{-1}),\qquad |v|>0.
\tag{13}
\]

An identity on that real circle would extend holomorphically to
\(z\ne0\). Along positive real \(z\to+\infty\), the first
exponential in (12) grows faster than every Laurent polynomial,
while the second decays. Therefore its Laurent coefficient must be
zero. Along negative real \(z\to-\infty\), the second exponential
then forces its coefficient to be zero. Their sum would be zero,
contradicting the nonzero even source part on the chosen circle.
The complex continuation tests an analytic identity of the complete
source; it changes neither the physical source nor the Haar domain.

Thus the `vac,pair` first-response error amplitude is not invariant
under at least one original marked sign. Its conditional variance
in (11) is nonzero on an open set. Haar measure has full support, so

\[
\boxed{\begin{aligned}
\int dU\,
\langle\widehat\tau_1(w-w_J)\rangle_{\mathrm{vac},\mathrm{pair}}^2
\;>\;
\int dU\,
\langle\widehat\tau_1(w-w_J)\rangle_{\varepsilon,\mathrm{pair}}^2
\end{aligned}}
\tag{14}
\]

at every period and mass in (1). At each fixed period the difference
is a continuous function of the original mass, strictly positive on
its closed prescribed interval. Its minimum on that interval is
therefore positive. This gives no numerical value or cutoff-uniform
rate for the improvement, and does not assert strict positive
definiteness of the full two-by-two removed matrix.

## 6. The remaining physical signal and contacts

The exact source sums in (6) and (8), followed by the original
remaining Haar integration, are the actual electric signed centers.
Their complete even and odd source coefficients remain coupled to
the same adjoint Wilson matrix. No sign of either sum follows from
the positive scalar even factors. Equations (10)--(14) reduce the
error matrix but do not provide its size relative to the actual
positive current \(Z_Nc_2\).

All six readouts and the partition satisfy their unchanged exact
integrals by (3)--(5). The original two physical histories used in
\(P\) and \(\widehat\delta\) remain independent: the finite sums
are performed separately in each history. Their actual paired
normalization remains \((Z_Nc_2)^4\). Neither conditional source
sum nor conditional even-star mean replaces that current.

Mass insertions preserve all selected center parities. For an
additional force or Ward contact, first form the whole original
source polynomial and then sum that polynomial inside the amplitude;
the small rectangle (2) is not assumed for a source with enlarged
support. Center multiplication commutes with every original invariant
link derivative, so the finite sums retain all differentiated source,
weight and density terms. The finite electric identity still contains
both terms

\[
Xk_J-\beta_N(Xx)k_J
=
-e^{-\beta_N}(Xx)\left[
I_{J+1}(\beta_N)\frac d{dx}\operatorname{tr}_{(J+1)/2}(U)
+I_{J+2}(\beta_N)\frac d{dx}\operatorname{tr}_{J/2}(U)
\right].
\tag{15}
\]

Both thermal arcs and every original contact stay in the full source.
The result is a strict source-specific reduction of the actual error
upper matrix. An effective current-relative bound, actual electric
origin exclusion, numerator endpoints and the original admissible
small-ratio family remain open. Ward, the ledger and the reviewed
score are unchanged.

## 7. Verification scope

The companion exact verifier checks the full original period-36
selected/marked geometry and all source-group parity cases, the exact
formal tensor identities giving (3), (6) and (8), and the complete
two-output covariance with its mixed source terms. These are method
checks with symbolic source coefficients; no smaller model or
numerical source is used as the physical problem. The strict
all-period statement (14) is the analytic argument in Section 5,
using the byte-pinned actual-source nonvanishing input.
