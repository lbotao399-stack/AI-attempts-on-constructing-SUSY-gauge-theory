# A local full-connection inverse at negative Wilson mass

5 December 2026. Human operator: Li Botao. Author: OpenAI ChatGPT,
GPT-6 Astra Pro, `/root/overlap_audit`. Existing Issue 150, task
`cliff40-16`, PR292; scientific input
`d43738025b4c6b7a4e8691e8e89e557bfacc2a07`; instruction input
`e845c9e2142ea5f679c229685ccc703efa0a819e`.

The result is an actual local inverse construction for the full Wilson
operator. It retains the complete original source polynomial and its
boundary term. It does not prove the interacting negative Ward numerator.
All four spinor rows, all three adjoint colors, every original fine site,
the thermal spin structure and signed Berezin orientation remain.

## 1. Full extension and its exact gap

Use the original fine Wilson operator at mass `-1/2`. Let an embedded
contractible box have coordinates `0,...,R` in each of its four directions,
where `R` is a positive integer; it does not wrap around the original
torus. Suppose its complete fundamental plaquettes obey

\[
\|I-U_p\|\le\frac1{480R}.
\tag{1}
\]

Choose the axial tree that visits the four coordinates in their fixed
original order. For any internal link, its tree-gauged transporter is an
ordered product of at most `3R` transported plaquettes. To see the count,
move the extra step in its direction through the later three coordinate
segments of the two root paths. Each elementary move contributes one
plaquette, and the total number of moves is the sum of the lengths of
those later segments. The factors are all unitary. Telescoping the
complete ordered product therefore gives

\[
\|I-U_e^{\text{tree gauge}}\|\le\frac1{160},
\qquad
\|I-\operatorname{Ad}U_e^{\text{tree gauge}}\|\le\frac1{80}.
\tag{2}
\]

The second inequality is the full adjoint-representation inequality
`||I-Ad U|| <= 2 ||I-U||`. The tree gauge acts on every original spinor
and color coordinate. Extend this gauge transformation to all sites by
any sitewise choice outside the box. Thus the original full operator and
all its sources are changed by one full unitary gauge transformation.

Now form the **extended gauge field**: keep the transformed internal
links and put every other link equal to the identity on the same full
thermal torus. This field is an auxiliary coefficient field in an exact
identity below; the original gauge measure is not replaced. In particular
the original antiperiodic temporal seam remains in both Dirac operators.

The complete one-axis Wilson hopping matrix has norm one. The two
original spin factors in that axis have orthogonal ranges, so the
one-axis difference has norm at most the largest adjoint-link difference.
Summing the four axes in (2),

\[
\big\|D_W(\text{extended gauge field},-1/2)
       -D_W(I,-1/2)\big\|\le\frac1{20}.
\tag{3}
\]

For every allowed full thermal momentum the literal free symbol gives

\[
\begin{aligned}
D_W(I,-1/2)^\dagger D_W(I,-1/2)
={}&\Big[\frac14+\sum_\mu(1-\cos p_\mu)\\
&\quad+2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu)\Big]I_4
\succeq\frac14I_4.
\end{aligned}
\tag{4}
\]

All momenta and all three colors are retained. Equations (3)--(4) prove

\[
\boxed{\begin{aligned}
\sigma_{\min}\big(D_W(\text{extended gauge field},-1/2)\big)
&\ge\frac9{20},\\
\big\|D_W(\text{extended gauge field},-1/2)^{-1}\big\|
&\le\frac{20}{9}.
\end{aligned}}
\tag{5}
\]

This is independent of the full lattice volume and of every original
link outside the box. No inverse of the actual rough full operator is
used in proving (5).

## 2. Full inverse tails, including the entire boundary row

Fix an original site `x`. Conjugate the extended full operator by the
positive scalar multiplication
`(20/21)^(dist(x,y))`, on every spinor and color at every site `y`.
Here `dist` is the nearest-neighbor distance on the original torus.
Across each edge the weight changes by a factor between `20/21` and
`21/20`. The one-axis change is at most `1/20`; the four-axis change is
at most `1/5`. Combining with (5), the conjugated operator has smallest
singular value at least `1/4`. Its full inverse has norm at most four.

Consequently each full twelve-by-twelve inverse block, and also its
entire row acting on all sites at distance at least `r`, obey

\[
\boxed{\begin{aligned}
\big\|D_W(\text{extended gauge field},-1/2)^{-1}_{xy}\big\|
&\le4\left(\frac{20}{21}\right)^{\operatorname{dist}(x,y)},\\
\left\|\sum_{\operatorname{dist}(x,y)\ge r}
 D_W(\text{extended gauge field},-1/2)^{-1}_{xy}\,\psi_y\right\|
&\le4\left(\frac{20}{21}\right)^r
\left(\sum_{\operatorname{dist}(x,y)\ge r}\|\psi_y\|^2\right)^{1/2}.
\end{aligned}}
\tag{6}
\]

The second line is an operator-row estimate, not an entrywise estimate
summed with an unrecorded volume factor. It follows directly from the
same weighted full inverse. Every boundary field remains on its right.

## 3. Exact complete physical-source identity

Retain the original source convention `eta^T lambda`, and left
Grassmann differentiation. At a fixed original gauge field, Berezin
integration by parts gives

\[
D_W(U,-1/2)\,\partial_\eta
\int d_C\lambda\,
 e^{-\lambda^TC D_W(U,-1/2)\lambda/2+\eta^T\lambda}
=-C^{-1}\eta
\int d_C\lambda\,
 e^{-\lambda^TC D_W(U,-1/2)\lambda/2+\eta^T\lambda}.
\tag{7}
\]

The minus sign is fixed by the stated left-source order: differentiating
`eta^T lambda` with respect to an original `lambda` gives `-eta`.
The same signed orientation multiplies every term. Apply the full
extended inverse, without altering the Gaussian being integrated:

\[
\boxed{\begin{aligned}
\partial_\eta\int d_C\lambda\,
 e^{-\lambda^TC D_W(U,-1/2)\lambda/2+\eta^T\lambda}
={}&-D_W(\text{extended gauge field},-1/2)^{-1}C^{-1}\eta
\int d_C\lambda\,
 e^{-\lambda^TC D_W(U,-1/2)\lambda/2+\eta^T\lambda}\\
&-D_W(\text{extended gauge field},-1/2)^{-1}
\big[D_W(U,-1/2)-D_W(\text{extended gauge field},-1/2)\big]
\partial_\eta\int d_C\lambda\,
 e^{-\lambda^TC D_W(U,-1/2)\lambda/2+\eta^T\lambda}.
\end{aligned}}
\tag{8}
\]

This identity holds at every source degree, including complete
saturation. It is a polynomial identity at all kernel strata of the
actual operator. The first term contains all original source contacts;
the second contains the entire original boundary and exterior cofactor.
No term is discarded at a singular background.

For the two-source coefficient, (8) is exactly the ordinary geometric
resolvent identity multiplied by the signed original Pfaffian. The
product of that Pfaffian with the actual inverse is interpreted by its
full complementary Pfaffian minors at a kernel point. Thus (8) does
not assume that the actual operator is invertible.

If every row where the two full operators differ is at distance at
least `r` from `x`, their difference has norm at most eight: every
one-axis unitary hopping difference is at most two. Equation (6) gives
the boundary coefficient bound

\[
\boxed{
\left\|\left[
D_W(\text{extended gauge field},-1/2)^{-1}
\big(D_W(U,-1/2)-D_W(\text{extended gauge field},-1/2)\big)
\right]_{x,\,\text{all original sites}}\right\|
\le32\left(\frac{20}{21}\right)^r.}
\tag{9}
\]

The object multiplied by this row remains the complete original
source derivative in (8). Equation (9) is not a bound for its ratio
to the original current autocorrelation. The original four-gluino
Ward contacts follow by further differentiation of the same complete
polynomial; they have not been replaced by a two-field approximation.

## 4. Why a cut-box inverse cannot replace the full extension

This is a test of the proposed auxiliary inverse, not a new regulator.
All links are exactly the identity. Keep all spinor and color coordinates
on a cylinder with `R` open temporal sites and periodic spatial sites.
Take any nonzero complete spinor-color vector satisfying
`gamma_0 u = -u`; no coordinate of the operator is removed. On temporal
site `n`, use the test vector `2^(-(n-1)) u`, constant in space. The
literal whole Wilson stencil cancels at every temporal site except the
last. Hence

\[
\frac{\|D_W(-1/2)\psi\|^2}{\|\psi\|^2}
=\frac{4^{-R}}{\sum_{n=1}^R4^{-(n-1)}}
=\frac3{4(4^R-1)}.
\tag{10}
\]

Every plaquette is flat, yet the smallest singular value is no larger
than the square root of (10). For a general mass `-1<m<0`, the same
calculation with `(1+m)^(n-1)` gives

\[
\frac{\|D_W(m)\psi\|^2}{\|\psi\|^2}
=\frac{[1-(1+m)^2](1+m)^{2R}}{1-(1+m)^{2R}}.
\tag{11}
\]

The failure also occurs in a fully open four-dimensional cube. Multiply
the temporal test in (10) by
`n(R+1-n)` in each of the three spatial directions. Direct sums give

\[
\begin{aligned}
\sum_{n=1}^R n^2(R+1-n)^2
&=\frac{R(R+1)(R+2)(R^2+2R+2)}{30},\\
\sum_{n=1}^R n(R+1-n)
&=\frac{R(R+1)(R+2)}6,\\
\sum_{n=1}^R(R+1-2n)^2
&=\frac{R(R-1)(R+1)}3.
\end{aligned}
\tag{12}
\]

The spatial centered differences are mutually orthogonal in this
product test; each changes the temporal spin sign, so their cross terms
with the temporal and scalar Wilson terms vanish. Keeping every scalar
cross term, the exact full Rayleigh quotient is

\[
\begin{aligned}
\frac{\|D_W(-1/2)\psi\|^2}{\|\psi\|^2}
={}&\frac3{4(4^R-1)}
 +\frac{45}{(4^R-1)(R^2+2R+2)}\\
&+\frac{90}{(R+1)(R+2)(R^2+2R+2)}
 +\frac{150}{(R^2+2R+2)^2}\\
&+\frac{30(R-1)}{(R+2)(R^2+2R+2)}.
\end{aligned}
\tag{13}
\]

For all `R>=32`, (13) is at most

\[
\frac{30}{32^2}+\frac{240}{32^4}
+\frac{3/4+45/32^2}{4^{32}-1}<\frac1{25}.
\tag{14}
\]

Thus even a flat fully open cube does not inherit the full-lattice
singular floor `1/5`. Equations (5)--(9) avoid this boundary error.

## 5. What the actual current moments do and do not add

At `m=-1/2`, `beta=4 log N`, the proved original-current spatial
plaquette bound at its prescribed single thermal cut is

written below in the potential-centered presentation: both `T` and
the entire original current column have that same presentation.

\[
\frac{\sum_a\|\sqrt{1-\operatorname{tr}U_p/2}\,
 T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\|_2^2}
 {N^3 Z_N c_2(t)}
\le
\frac{14375/2+6\log(13/2)+3\log1536
 +(2093/10)\log(4\log N)}{12\log N}.
\tag{15}
\]

This is the actual theorem in
[negative_mass_actual_current_moments.md][moments], equations (19)--(20).
At that same cut a spatial box has exactly `3R^2(R+1)` plaquettes.
Since `||I-U_p||^2=2(1-tr U_p/2)`, the positive same-cut expectation
of the capped sum

\[
\min\left\{1,\ 460800R^2
 \sum_{p\text{ in that spatial box}}(1-\operatorname{tr}U_p/2)\right\}
\tag{16}
\]

is at most `1382400 R^4(R+1)` times the right side of (15). The
capped sum equals one whenever a spatial plaquette violates (1).
All currents and the signed physical normalization remain unchanged.

A four-dimensional box would require its own complete many-time form
estimate. Positive transfer does not identify the original signed
four-dimensional Pfaffian history with a positive classical joint
measure. Thus (15) alone does not justify a four-dimensional union
bound. Nor does a small multiplier on the unchanged current give a
relative bound for the differentiated-curvature and boundary source
in (8). These are the precise remaining interfaces for this route.

The original numerator and the already certified positive endpoint
are unchanged. B08.3.3 still requires the actual negative numerator
on the one prescribed family, and B08.3.5 still requires its original
small-cap admissible or controlled-residual witnesses. No score is
claimed for (1)--(16).

## 6. Verification boundary

`check_full_connection_negative_mass_parametrix.py` directly evaluates
the complete twelve-coordinate Wilson stencil on the cylinder and
cube tests, verifies every rational constant and tree plaquette count,
and checks (7)--(8) in every odd source coefficient slot of three
complete twelve-coordinate signed Gaussian fixtures. The fixtures
include an exact four-coordinate kernel and the saturated twelve-zero
kernel. They test the full source contact and Berezin signs; they are
not asserted to be interacting gauge integrals. The written argument
proves (1)--(16) on their stated domains.

[moments]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/negative_mass_actual_current_moments.md
