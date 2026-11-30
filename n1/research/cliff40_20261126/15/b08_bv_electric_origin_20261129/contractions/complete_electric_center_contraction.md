# Complete electric center contraction and a conditional signed-certificate obstruction

29 November 2026, America/New_York. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/staple_tensor_extension`.
Task `cliff40-15`, Issue 149, original Wilson–Majorana B08.3.
Input: PR #231, `a00e789ab1062eeca85dc33fa8f1c42cccb71fce`,
tree `dd2d335aa89241f018e3f607e496b88f7d113a50`.

This calculation contracts every selected temporal-link center sign in
the complete electric responses and their nine weighted source products.
It obtains an exact positive lower term for the squared remainder, with
the physical weighted mixed term retained. That term prevents the joint
origin-exclusion certificate from succeeding **conditionally** on an open
set of original boundary data, at every admitted period and mass. The
remaining continuous gauge integration is not evaluated. No physical
simultaneous zero, physical numerator endpoint or global failure of the
joint certificate is asserted.

The numerical result is a complete center-orbit contraction, not a
replacement of the physical electric source by prescribed coefficients.
The original complementary Pfaffians, both electric source signs, every
clover leaf, all spinor contractions, both thermal arcs and independent
physical histories remain.

## 1. The exact complete-source center dependence

Retain the original domain

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad \beta_N=4\log N,\qquad
J=\lceil64\log N\rceil-2.
\tag{1}
\]

The readouts \(\widehat\tau_i(U,m)\), \(i=1,2\), are the original
complete real Berezin polynomials for
\(\ell_i\langle\partial_0^c T_0\,\chi(0)\rangle\), before gauge
integration. Their finite centers and nine products are those of the
[pinned signed reduction](../../b08_bv_joint_remainder_20261129/signed/electric_response_zero_exclusion.md).

Use the original selected temporal links whose starting spatial
coordinates sum to zero modulo three. There are \(N^4/3\) such links,
and no original plaquette meets two of them. For each selected link,
\(\varepsilon_e\in\{1,-1\}\) denotes multiplication of its entire
original \(SU(2)\) matrix by that center sign. The normalized center
sum is

\[
\langle H\rangle_\varepsilon
=2^{-N^4/3}\sum_{\varepsilon\in\{1,-1\}^{N^4/3}}H(\varepsilon).
\tag{2}
\]

Equation (2), followed by the original continuous Haar integration,
is an exact order of integration. No physical gauge field is removed.
The adjoint Wilson matrix and every oriented complementary Pfaffian
are invariant under these signs, including on singular fermion charts.
An original clover leaf acquires only the product of its boundary
center signs. The inverse-oriented leaf acquires the same sign.

For the centered electric sink, the selected edge in a leaf, when
present, starts in one of the four slices
\(t-2,t-1,t,t+1\). There are \(4N^3/3\) such selected edges.
For the complete probe \(\chi(0)\), the only possible selected edges
are the two at spatial origin and times \(N-1,0\). The two sets are
disjoint throughout (1).

The index \(\varnothing\) below means that a leaf meets no selected
edge, and \(\varepsilon_\varnothing=1\). Group each original
sink/probe leaf pair according to those two edge labels, retaining its
full signed Clifford contraction and entire complementary Pfaffian in
\(\widehat\tau_{i;e f}\). This grouping gives the exact identity

\[
\widehat\tau_i(\varepsilon U,m)
=\sum_{\substack{e=\varnothing\ \mathrm{or}\ e\ \mathrm{a\ sink\ edge}\\
                  f=\varnothing\ \mathrm{or}\ f\ \mathrm{a\ probe\ edge}}}
\widehat\tau_{i;e f}(U,m)\,\varepsilon_e\varepsilon_f.
\tag{3}
\]

The centered time difference retains its two coefficients \(-1/2,+1/2\)
inside the original grouped polynomials. Equation (3) is not a claim
that every group is nonzero, nor that the groups have independent
coefficients. Their complete physical dependencies are retained.
There are at most

\[
\left(1+\frac{4N^3}{3}\right)3=4N^3+3
\tag{4}
\]

groups. All selected links outside these sink and probe sets leave both
complete electric source polynomials invariant. Their number is

\[
\frac{N^4}{3}-\frac{4N^3}{3}-2>\frac{N^4}{4}.
\tag{5}
\]

The full mass insertion is also invariant under these center signs,
so (3) and (5) continue to hold after mass differentiation. No analogous
small support statement is silently assumed for an additional gauge
force or Ward-contact source.

## 2. All nine weighted products, including every mixed source group

At fixed remaining variables, write \(w_e(\varepsilon_e)\) for the
product of the six original Wilson plaquette factors in the star of
selected link \(e\), and \(w_{J,e}(\varepsilon_e)\) for the product
of the six original finite character factors. In the original staple
notation,

\[
w_e(\varepsilon_e)=e^{-6\beta_N}e^{\varepsilon_e v_e\cdot q_e},
\qquad
w_{J,e}(\varepsilon_e)=\prod_{p\ni e}k_J(\varepsilon_e x_p).
\tag{6}
\]

The original unselected plaquette factors remain outside these products.
Here \(q_e\) is the original link quaternion and
\(x_p=\operatorname{tr}_{\mathbf2}U_p/2\). The finite kernel is strictly
positive on the full original domain, by the
[pinned finite-weight proof](../../b08_bv_joint_remainder_20261129/current/inputs/finite_character_positive_weight.md).

For each of the three actual weights \(w^2,ww_J,w_J^2\), replace
\(\rho_e\) in the next formula by, respectively,
\(w_e^2,w_e w_{J,e},w_{J,e}^2\). For a source-group pair in (3), the
complete selected-sign contraction is

\[
\begin{aligned}
&\left\langle
\prod_h\rho_h(\varepsilon_h)\,
\varepsilon_e\varepsilon_f\varepsilon_{e'}\varepsilon_{f'}
\right\rangle_\varepsilon\\
&\quad=
\prod_h\frac{\rho_h(1)+
(-1)^{\mathbf1_{h\in\{e,f\}\,\triangle\,\{e',f'\}}}\rho_h(-1)}2.
\end{aligned}
\tag{7}
\]

The symbol \(\triangle\) in (7) means that an edge occurs in exactly
one of the two displayed sets; occurrences of \(\varnothing\) are
ignored. Multiply (7) by the original
\(\widehat\tau_{i;e f}\widehat\tau_{j;e'f'}\), sum every group pair,
and restore all unselected factors. For \((i,j)=(1,1),(1,2),(2,2)\),
this gives the nine complete weighted source products.

In particular, every off-diagonal group product remains. It is zero
under the unweighted sign sum only when its odd signs are unmatched.
Under any of the three physical weights, its actual value is the
possibly nonzero odd factor in (7).

The matrix of (7) has additional exact structure. After dividing by
the positive product of even factors, its sink part has entries one
on the diagonal, the single-edge means in the constant row, and the
products of those means off the diagonal. Its probe part has the
identical three-by-three form. Their complete tensor product gives
the matrix on all \(4N^3+3\) groups. This factorization does not delete
any mixed source coefficient or assume independent source groups.

At \(N=36\), the executed geometry check accounts for

\[
\begin{array}{c|r}
\text{original quantity}&\text{exact count}\\ \hline
\text{selected temporal links}&559872\\
\text{selected sink edges}&62208\\
\text{selected probe edges}&2\\
\text{source-invariant selected signs}&497662\\
\text{electric sink clover leaves}&1119744\\
\text{complete probe clover leaves}&24\\
\text{complete sink/probe leaf-pair slots}&26873856\\
\text{possible selected-sign groups}&186627\\
\text{ordered source-group products}&34829637129
\end{array}
\tag{8}
\]

The verifier enumerates every original sink and probe leaf and its
selected edge. The product mapping retains all 26,873,856 leaf-pair
slots. It does not claim to evaluate their fermion coefficients or to
materialize 34,829,637,129 weighted polynomial products.

## 3. An exact lower term for the full squared remainder

The subscripts `vac` and `mark` now identify factors of the existing
weights, not new physical sources. `vac` contains exactly the selected
stars counted in (5), and `mark` contains everything else. Thus

\[
w=w_{\mathrm{vac}}w_{\mathrm{mark}},\qquad
w_J=w_{J,\mathrm{vac}}w_{J,\mathrm{mark}}.
\tag{9}
\]

The normalized sign sum over the `vac` factors is denoted by
\(\langle\cdot\rangle_{\mathrm{vac}}\). Both complete source
polynomials are independent of these signs. The sum over all remaining
selected signs is \(\langle\cdot\rangle_{\mathrm{mark}}\). For the
entire two-component source column, the exact conditional error matrix is

\[
\begin{aligned}
&\left\langle
(w-w_J)^2
\begin{pmatrix}
\widehat\tau_1^2&\widehat\tau_1\widehat\tau_2\\
\widehat\tau_1\widehat\tau_2&\widehat\tau_2^2
\end{pmatrix}\right\rangle_\varepsilon\\
={}&\langle w_{\mathrm{vac}}^2\rangle_{\mathrm{vac}}
\left\langle
\left(w_{\mathrm{mark}}-
\frac{\langle w_{\mathrm{vac}}w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}}
{\langle w_{\mathrm{vac}}^2\rangle_{\mathrm{vac}}}
w_{J,\mathrm{mark}}\right)^2
\begin{pmatrix}
\widehat\tau_1^2&\widehat\tau_1\widehat\tau_2\\
\widehat\tau_1\widehat\tau_2&\widehat\tau_2^2
\end{pmatrix}
\right\rangle_{\mathrm{mark}}\\
&+\left[
\langle w_{J,\mathrm{vac}}^2\rangle_{\mathrm{vac}}
-\frac{\langle w_{\mathrm{vac}}w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}^2}
{\langle w_{\mathrm{vac}}^2\rangle_{\mathrm{vac}}}
\right]
\left\langle w_{J,\mathrm{mark}}^2
\begin{pmatrix}
\widehat\tau_1^2&\widehat\tau_1\widehat\tau_2\\
\widehat\tau_1\widehat\tau_2&\widehat\tau_2^2
\end{pmatrix}\right\rangle_{\mathrm{mark}}.
\end{aligned}
\tag{10}
\]

The coefficient in square brackets is nonnegative by the ordinary
two-function Cauchy inequality on the complete `vac` sign set.
Both matrices on the right are positive semidefinite. Expanding the
first square recovers the original three terms with coefficients
\(1,-2,1\); the weighted mixed term is essential.

Apply Cauchy's inequality only to the final marked average in (10).
The exact conditional error matrix is at least

\[
\begin{aligned}
&\frac{
\langle w_{J,\mathrm{vac}}^2\rangle_{\mathrm{vac}}
-\langle w_{\mathrm{vac}}w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}^2/
 \langle w_{\mathrm{vac}}^2\rangle_{\mathrm{vac}}}
{\langle w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}^2}\\
&\qquad\times
\begin{pmatrix}
\langle w_J\widehat\tau_1\rangle_\varepsilon^2&
\langle w_J\widehat\tau_1\rangle_\varepsilon
\langle w_J\widehat\tau_2\rangle_\varepsilon\\
\langle w_J\widehat\tau_1\rangle_\varepsilon
\langle w_J\widehat\tau_2\rangle_\varepsilon&
\langle w_J\widehat\tau_2\rangle_\varepsilon^2
\end{pmatrix}.
\end{aligned}
\tag{11}
\]

Consequently, whenever the coefficient in (11) is at least one, the
exact conditional error matrix minus the conditional finite-center
outer product is positive semidefinite. None of the three joint
origin-exclusion tests in the pinned signed reduction can then
succeed on that conditional integral. This holds for the actual two
source polynomials, with all their dependencies and signs, including
the case where the conditional center is zero.

Equation (11) is a lower bound on the **actual squared-remainder
matrix**. It is not a lower bound on an upper scalar error budget,
and it makes no assertion that the actual signed integration error
has a large magnitude.

## 4. Exact aligned-star evaluation at every admitted period

Consider compatible original boundary data for which every `vac` star
has six identity staples and its selected link has representative
\(I\). Its two center values are exactly

\[
\begin{array}{c|cc}
&\varepsilon_e=1&\varepsilon_e=-1\\ \hline
w_e&1&N^{-48}\\
w_{J,e}&k_J(1)^6&k_J(-1)^6.
\end{array}
\tag{12}
\]

Such data are compatible with the original periodic lattice: all links
equal to the identity provide one assignment. The inequalities below
are strict, so they persist on an open neighborhood of these boundary
data. The source is never replaced by its value at the all-identity
configuration; (10)--(11) hold for the complete source throughout that
neighborhood.

For (12), the coefficient in (11) is exactly

\[
\begin{aligned}
&\left[
\frac{2\{k_J(1)^{12}+k_J(-1)^{12}\}}
{\{k_J(1)^6+k_J(-1)^6\}^2}
\right]^{N^4/3-4N^3/3-2}\\
&\quad\times\left[
1-\left\{
\frac{\{k_J(1)^6+N^{-48}k_J(-1)^6\}^2}
{(1+N^{-96})\{k_J(1)^{12}+k_J(-1)^{12}\}}
\right\}^{N^4/3-4N^3/3-2}\right].
\end{aligned}
\tag{13}
\]

All factors in (13) are from the actual finite character kernel at the
prescribed cutoff. No cutoff is increased.

The pinned tail estimates give

\[
N^{-276}<q_{N,J}<N^{-128},\qquad k_J(1)=1-q_{N,J}.
\tag{14}
\]

For the alternating tail at \(-1\), the ratio of successive positive
omitted coefficient masses is explicitly

\[
\frac{(n+2)^2 I_{n+2}(\beta_N)}{(n+1)^2 I_{n+1}(\beta_N)}
\le\frac{\beta_N(n+2)}{2(n+1)^2}
\le\frac{17}{512}<\frac1{16},\qquad n\ge J+1.
\]

The positive Bessel series proves the first inequality, and
\(n+1\ge16\beta_N>224\) proves the second. The first omitted
mass bounds the positive tail by \(16/15\) times that mass, and the
alternating tail has magnitude at least \(15/16\) times that mass.
Therefore

\[
\frac{225}{256}q_{N,J}
<\left|N^{-8}-k_J(-1)\right|
\le q_{N,J}.
\tag{15}
\]

The sign of this alternating tail is the sign of its first term; both
parities of \(J\) are retained. Since \(N^8q_{N,J}<1/2\), both
\(N^8k_J(-1)\) and \(k_J(1)\) exceed \(1/2\). Equation (15) gives

\[
\left|N^8k_J(-1)-k_J(1)\right|>
\frac{N^8q_{N,J}}4.
\]

Factor the difference of sixth powers and retain all six positive
terms. The result is

\[
\begin{aligned}
\left|k_J(-1)^6-N^{-48}k_J(1)^6\right|
&>\frac{3}{64}N^{-40}q_{N,J}\\
&>\frac1{32}N^{-316}.
\end{aligned}
\tag{16}
\]

The exact two-sign Gram determinant identity is

\[
\begin{aligned}
&(1+N^{-96})\{k_J(1)^{12}+k_J(-1)^{12}\}
-\{k_J(1)^6+N^{-48}k_J(-1)^6\}^2\\
&\qquad=\{k_J(-1)^6-N^{-48}k_J(1)^6\}^2.
\end{aligned}
\tag{17}
\]

Its denominator in (13) is less than four. Equations (16)--(17)
therefore prove

\[
1-
\frac{\{k_J(1)^6+N^{-48}k_J(-1)^6\}^2}
{(1+N^{-96})\{k_J(1)^{12}+k_J(-1)^{12}\}}
>2^{-12}N^{-632}.
\tag{18}
\]

Also \(k_J(1)^6>1/2\) and \(k_J(-1)^6<64N^{-48}<1/16\).
Their ratio is less than \(1/8\), giving

\[
\frac{2\{k_J(1)^{12}+k_J(-1)^{12}\}}
{\{k_J(1)^6+k_J(-1)^6\}^2}
>\frac{130}{81}>\frac32.
\tag{19}
\]

For every integer exponent at least one, \(1-(1-u)^k\ge u\) when
\(0<u<1\). Substituting (18)--(19) into (13) gives the strict lower
bound

\[
\left(\frac32\right)^{N^4/3-4N^3/3-2}
2^{-12}N^{-632}>1.
\tag{20}
\]

For the final inequality, take logarithms and use
\(\log(3/2)>1/3\), \(\log2<1\), \(\log N<N\), and (5):

\[
\frac{N^4}{12}-632N-12
\ge(3888-632)N-12=3256N-12>0.
\tag{21}
\]

This proves the conditional obstruction for every period and mass in
(1). It does not prove an obstruction after the continuous outer Haar
integration.

## 5. Exact finite-cutoff intervals

The executable evaluates all 229 retained character labels at
\(N=36,J=228\), at both endpoints \(1,-1\). It uses the pinned
4096-bit outward integer arithmetic and positive Bessel series from
the complete joint-staple calculation. The exact result includes

\[
2^{-832}<q_{36,228}<2^{-831},\qquad
2^{-832}<k_{228}(-1)-36^{-8}<2^{-831},
\tag{22}
\]

and

\[
2^{-2073}<
\frac{\{k_{228}(-1)^6-36^{-48}k_{228}(1)^6\}^2}
{(1+36^{-96})\{k_{228}(1)^{12}+k_{228}(-1)^{12}\}}
<2^{-2072}.
\tag{23}
\]

The first factor of (13), before taking its 497662-th power, is
strictly between \(2(1-2^{-240})\) and \(2\). Bernoulli's inequality
and

\[
2^{18}<497662<2^{19},\qquad
2\cdot497662<2^{240},\qquad
2\cdot497662<2^{2072}
\]

then give the complete coefficient bound

\[
\boxed{
2^{495605}<
\frac{
\langle w_{J,\mathrm{vac}}^2\rangle_{\mathrm{vac}}
-\langle w_{\mathrm{vac}}w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}^2/
 \langle w_{\mathrm{vac}}^2\rangle_{\mathrm{vac}}}
{\langle w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}^2}
<2^{495609}.}
\tag{24}
\]

For completeness, if the defect in (23) is denoted by its entire
displayed fraction, the second factor of (13) lies between one half
of 497662 times that fraction and 497662 times that fraction. The
first factor after exponentiation lies between \(2^{497661}\) and
\(2^{497662}\). These four integer comparisons prove both endpoints
in (24), without evaluating an enormous floating-point power.

The receipt includes the complete dyadic endpoint data for the three
one-star contractions and the finite mean. These are conditional
gauge-kernel values. Neither electric signed center is numerically
evaluated by this calculation.

## 6. The odd-source improvement remains exact

The original full-slice center change multiplying every spatial link
on slices \(t-1,t+1\) by \(-I\) leaves the adjoint fermion matrix
unchanged and changes both complete \(\widehat\tau_i\) by a minus
sign. It affects only temporal plaquettes in the four sink slabs.
Consequently it leaves every `vac` factor in (9) unchanged.

If one first averages that two-element orbit, replace
\(w_{\mathrm{mark}}\) and \(w_{J,\mathrm{mark}}\) in (10) by their
odd parts under that exact full-slice change, and include the paired
boundary orbit in the marked average. The same expansion proves
(10)--(11) verbatim for this smaller, source-adapted error matrix.
The vacuum coefficient is still (13). Thus (20) and (24) also obstruct
the conditional origin-exclusion certificate after that improvement.

This does not equate any unweighted cancellation with a weighted
center. It retains the signed odd full and finite weights, including
their weighted mixed product. A separate component of this packet
proves the full-slice source identity in detail.

## 7. Why the conditional obstruction is not a global one

For a selected link with three identity and three negative-identity
staples, the two full-star center values are both \(N^{-24}\).
The two finite-star center values are both
\(\{k_J(1)k_J(-1)\}^3\). Hence its two-sign Gram determinant in
(17), with those actual values, is exactly zero.

Compatible periodic center-valued boundary assignments can make
this true at every `vac` link. At a selected spatial site, prescribe
the temporal plaquette signs on the three outgoing spatial edges
to be positive and those on the three incoming edges to be negative.
No spatial edge joins two selected sites, so these prescriptions do
not conflict. Impose them at every `vac` time. For each spatial edge,
use one of the four marked sink slabs to make the product of its
temporal plaquette signs equal to one. Starting from spatial-link
sign one at time zero and successively multiplying by these plaquette
signs constructs periodic spatial-link signs; all temporal-link
representatives remain the identity. Every `vac` star then has exactly
three plus and three minus staples.

For this complete assignment, both vacuum weights are constant on
the selected center-sign orbit, and the coefficient in (11) is zero.
The source coefficients are not assigned surrogate values in this
example. Its purpose is solely to show that the strict lower coefficient
in (20) cannot hold uniformly over all remaining gauge data.

The all-identity neighborhood and this zero-staple assignment are
conditional data of the original lattice. Neither supplies the
continuous gauge averages needed for actual joint origin exclusion,
nor a counterexample to physical nonvanishing. A global conclusion
would require the remaining complete source-weighted integration,
not an inference from one of these conditional regions.

## 8. Original boundaries, contacts and normalization

The calculation starts from the original complete source polynomials
and the actual finite product \(w_J\). If the electric mark is instead
written by differentiating finite kernels, its exact discrepancy is
still

\[
Xk_J-\beta_N(Xx)k_J
=-e^{-\beta_N}(Xx)\left[
I_{J+1}(\beta_N)\frac d{dx}\operatorname{tr}_{(J+1)/2}(U)
+I_{J+2}(\beta_N)\frac d{dx}\operatorname{tr}_{J/2}(U)
\right].
\tag{25}
\]

Both boundary terms in the
[pinned complete finite mark](../../b08_bv_joint_remainder_20261129/current/complete_marked_current_comparison.md)
remain. No differentiated kernel is substituted for the original
electric source.

Center multiplication commutes with the original invariant link
derivatives. Mass differentiation inserts the entire original mass
polynomial, which is center invariant. Thus these exact center sums
can be performed on the complete original differentiated identity;
none of its source, density, Pfaffian or Ward contact terms is set to
zero. The small rectangle in (3) is only used for the stated electric
responses and their mass insertions.

The nine source products use their common auxiliary gauge field and
their two complete fermion copies. The two physical histories used
to form the numerator and determinant remain independent. All source
and Pfaffian normalizations are unchanged. Dividing by the actual
positive physical current, where required, preserves the displayed
matrix order; this calculation supplies no new lower estimate for
that denominator. The original paired denominator \((Z_Nc_2)^4\)
is not replaced by any conditional norm.

## 9. Executed scope and remaining estimate

Run

```sh
python3 -I -B verify_complete_electric_center_contraction.py
```

The check has exactly three primary verification groups: complete
original source geometry; exact three-weight contraction algebra; and
the actual-cutoff conditional character certificate. These groups
validate pinned source bytes, original period-36 clover geometry, all
leaf-pair coverage counts, the exact three-weight Schur identity, both
actual endpoint character sums, the conditional finite interval (24),
and the zero-staple degeneracy. Four scalar rational checks belong to
the single algebra group. They validate identities, not a smaller
physical model.

The all-period statements (3)--(7), (10)--(21) and the zero-staple
construction are analytic proofs. The interval (24) is an executed
finite result at the original cutoff. The physical finite signed
centers, the nine fully outer-integrated weighted products, actual
same-mass numerator endpoints, determinant margin on the possible-zero
set and original small-ratio family remain unproved. Ward, the ledger
and the reviewed score are unchanged.
