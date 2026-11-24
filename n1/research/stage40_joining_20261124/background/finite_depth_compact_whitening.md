# Finite-depth compact whitening with its complete Haar Jacobian

**24 November 2026. Human operator: Li Botao. AI author: ChatGPT,
GPT-6 Astra Pro, background-locality agent. Issue 27; Wilson–Majorana.**
Input: 3a1ef24ce9aa14136449c3935b159c9be1332f9c.

This note constructs an exact, gauge-covariant, finite-depth change of
every nonforest compact link. Its tangent whitens the actual local
staircase Hessian with an explicit residual. Its forward dependence is
finite, and its entire field-dependent Haar Jacobian has genuinely
supported, convergent, complete coarse-coefficient atoms.

The spatial exponent and analytic radius proved below depend on the
polynomial degree. They are not the pinned fixed exponents uniformly in
that degree or in a later-depth trajectory. The complete transformed
nonlinear action, Pfaffian and original source polynomial remain.

## 1. Actual Hessian and constants

Use the full right relative links of the
[staircase construction](../../stage35_followup_20261124/compact/staircase_reconstruction.md).
There are 244 nonforest links and 80 independent forest Haar variables
per cell. Only the former are changed. All Lie-algebra maps below act
on the complete three-dimensional gauge tangent; the Majorana spinor
is never expanded or reduced.

The existing local reference is

\[
 H_0=\mathcal S''(0;\bar U),\qquad
 c=\frac1{30672\pi^2},\qquad
 q=1-\frac c{32},\qquad P=\mathbf1-\frac{H_0}{32}.
 \tag{1}
\]

Here \(\mathcal S\) includes the complete normalized 81-path gauge
kernel. Retain every inherited first-block parameter bound and, for the
application below, the coupled coarse domain

\[
 0<g,\qquad
 0\le\delta\le\min\left\{g^2,\frac1{13250304\pi^2}\right\}.
 \tag{2}
\]

The proof in
[zero-centered compact support](../../stage40_locality_20261124/background/zero_centered_compact_support.md),
equations (6)–(8), gives

\[
 2c\mathbf1\le H_0<(32)\mathbf1,\qquad
 0\le P\le q\mathbf1.
 \tag{3}
\]

No stationary mean enters (1). Its nonzero first derivative is retained.
Use \(R_0=40\) for the matrix range and the actual coarse-argument range,
as justified in section 3 of that same proof. The fine-link ball count
and the weighted block row/column norm are those of the
[finite polynomial theorem](../../stage40_followup_20261124/quartic/finite_range_whitening_and_actual_law.md):

\[
 b(R)=4(2\lceil R\rceil+3)^4,\qquad
 \eta=-\frac{\log q}{2R_0}.
 \tag{4}
\]

The norm takes the larger of the row and column sums of the full
three-by-three block operator norms with weight
\(e^{\eta\operatorname{dist}(e,f)}\). A block of \(P^n\) vanishes beyond
\(nR_0\) and has norm at most \(q^n\). Consequently

\[
 \|P^n\|_\eta\le b(nR_0)q^{n/2}.
 \tag{5}
\]

Define the following explicit finite number:

\[
 K=\log32+
 4(2R_0+3)^4
 \frac{1+11\sqrt q+11q+q^{3/2}}{(1-\sqrt q)^5}.
 \tag{6}
\]

The identity
\(\sum_{n\ge0}(n+1)^4r^n=(1+11r+11r^2+r^3)/(1-r)^5\)
shows that \(K\) bounds
\(\log32+\sum_{n\ge1}b(nR_0)q^{n/2}\).
Choose, once and independently of volume and the degree \(N\),

\[
 M=\lceil32K\rceil,\qquad
 s=\frac1{2M},\qquad
 \varepsilon=\frac K{2M}\le\frac1{64}.
 \tag{7}
\]

Here \(M\) counts the compact layers and \(s\) is the fractional
power in this note. The original small coordinate radius \(s_*\) below
keeps its original meaning.

## 2. A small finite polynomial whose repeated tangent whitens

For any integer \(N\ge1\), set

\[
 S_N=32^{-s}\sum_{n=0}^N\frac{(s)_n}{n!}P^n,\qquad
 B_N=S_N-\mathbf1.
 \tag{8}
\]

The rising product is
\((s)_0=1\) and \((s)_n=s(s+1)\cdots(s+n-1)\) for \(n\ge1\).
For \(0<s\le1\),

\[
 0<\frac{(s)_n}{n!}
 =s\prod_{j=1}^{n-1}\frac{s+j}{j+1}\le s
 \quad(n\ge1),\qquad
 0\le1-32^{-s}\le s\log32.
 \tag{9}
\]

Equations (5)–(9) prove the uniform estimate

\[
 \boxed{\quad \|B_N\|_\eta\le sK=\varepsilon.\quad}
 \tag{10}
\]

In particular both unweighted block row and column norms are at most
\(\varepsilon\). The matrix is symmetric, positive after adding
identity, and has range at most \(NR_0\). Its individual coefficients
have the actual finite background dependence of the polynomial in
\(H_0\), not merely its endpoint range.

The full infinite series in (8) equals \(H_0^{-s}\). Positivity of its
coefficients and (9) give the spectral error

\[
 0\le\mathbf1-H_0S_N^{2M}
       \le\frac{q^{N+1}}{1-q}\,\mathbf1.
 \tag{11}
\]

To verify (11), on a spectral value of \(P\) write the truncated series
as \(1-t\) times the full one. Its relative omitted tail satisfies
\(0\le t\le s q^{N+1}/(1-q)\), and
\(1-(1-t)^{2M}\le2Mt\). The actual relative tail is always below one;
the displayed upper estimate need not be.

There is also a direct weighted row/column bound. Let \(h_n\) be the
coefficient of \(z^n\) in
\(\left(\sum_{j=0}^N(s)_jz^j/j!\right)^{2M}\).
Coefficient positivity and
\((1-z)^{-2Ms}=(1-z)^{-1}\) prove

\[
 0\le h_n\le1,\qquad h_n=1\ (0\le n\le N),\qquad
 h_n=0\ (n>2MN).
 \tag{12}
\]

Thus the exact residual polynomial is

\[
 H_0S_N^{2M}-\mathbf1
 =\sum_{n=N+1}^{2MN+1}(h_n-h_{n-1})P^n,\qquad
 |h_n-h_{n-1}|\le1.
 \tag{13}
\]

Applying (5) and
\((N+2+j)^4\le(N+2)^4(j+1)^4\) gives

\[
 \boxed{\quad
 \|H_0S_N^{2M}-\mathbf1\|_\eta
 \le(K-\log32)(N+2)^4q^{(N+1)/2}.
 \quad}
 \tag{14}
\]

This is a real block row/column estimate. It is not yet a bound in a
fixed exponential norm of the full background support.

## 3. An exact compact realization of the tangent

For a complete relative group matrix \(V_e\), its chord is the
traceless anti-Hermitian matrix

\[
 \operatorname{chord}(V_e)=\frac{V_e-V_e^{-1}}2.
 \tag{15}
\]

The block matrix \(B_N\) acts on these full Lie-algebra elements in
their original gauge frames. Write \(Y=B_N\operatorname{chord}(V)\).
Define the symmetric compact map

\[
 \boxed{\quad
 \Phi_{B_N}(V)_e=e^{Y_e/2}\,V_e\,e^{Y_e/2}.
 \quad}
 \tag{16}
\]

Every real compact configuration is mapped to a compact configuration.
The exponentials in (16) are retained exactly.

For two unitary matrices, inversion is an operator-norm isometry, so

\[
 \|\operatorname{chord}(V)-\operatorname{chord}(W)\|
       \le\|V-W\|.
 \tag{17}
\]

For anti-Hermitian matrices the Duhamel integral, whose two exponential
factors are unitary, gives

\[
 \|e^A-e^B\|\le\|A-B\|.
 \tag{18}
\]

Given any target compact field \(W\), the inverse of (16) is the
solution of the fixed-point equation

\[
 V_e=e^{- [B_N\operatorname{chord}(V)]_e/2}
          W_e
       e^{- [B_N\operatorname{chord}(V)]_e/2}.
 \tag{19}
\]

The two factors in (19) cost one half each in (18). Equations (10),
(17), and (18) therefore make its contraction constant at most
\(\varepsilon<1\) in the product supremum metric. The complete compact
product is complete, so (19) has exactly one solution for every \(W\).

The same calculation, with the unweighted column bound for the sum
norm and both row and column bounds for the Euclidean sum norm, proves
for \(p=1,2,\infty\)

\[
 (1-\varepsilon)\|V-W\|_p
 \le\|\Phi_{B_N}(V)-\Phi_{B_N}(W)\|_p
 \le(1+\varepsilon)\|V-W\|_p.
 \tag{20}
\]

Here \(\|V-W\|_p\) means the indicated \(\ell^p\) norm of the
nonnegative numbers \(\|V_e-W_e\|_{\rm op}\).
For the lower bound subtract the same unitary-left-and-right
translate of \(V-W\); the remaining term has norm at most
\(\varepsilon\|V-W\|_p\). For \(p=2\) the required matrix bound follows
from the row/column Schur estimate.

The derivative is invertible by the calculation in section 5.
Consequently (16) and its unique inverse are real analytic, and (16)
is an orientation-preserving global diffeomorphism. Its forward
dependence has radius at most \(NR_0+4\). Its inverse is not asserted
to have finite dependence and is not substituted into the integrand.

Take the exact finite composition

\[
 F_N=\underbrace{\Phi_{B_N}\circ\cdots\circ\Phi_{B_N}}_{M
                  \ {\rm factors}}.
 \tag{21}
\]

It fixes the identity field, is a global compact diffeomorphism, and
has forward fine/background range at most \(M(NR_0+4)\).
Its bounds (20) are \((1-\varepsilon)^M\) and
\((1+\varepsilon)^M\). The number \(M\) was fixed before \(N\).

## 4. The actual Hessian, including the nonzero force

At the identity, differentiation of the complete group map gives

\[
 D\Phi_{B_N}(\mathbf1)=\mathbf1+B_N=S_N,\qquad
 DF_N(\mathbf1)=S_N^M.
 \tag{22}
\]

There is a reason for using the symmetric form (16). It obeys exactly

\[
 \Phi_{B_N}(V^{-1})=\Phi_{B_N}(V)^{-1},
 \qquad F_N(V^{-1})=F_N(V)^{-1},
 \tag{23}
\]

where all input links are inverted together. Indeed the chord and
therefore \(Y\) change sign, and the two outside exponentials have
the same order in the inverse.

Near identity, take the ordinary local logarithm only to differentiate
this identity. The logarithmic coordinate map of \(F_N\) is odd.
Its second derivative at zero is consequently exactly zero.
In the chain rule for the actual gauge action, the possible additional
term is \(\mathcal S'(0)D^2F_N(0)\), in these logarithmic coordinates;
it vanishes without assuming \(\mathcal S'(0)=0\). Hence

\[
 \boxed{\quad
 \left[\mathcal S\bigl(E(\bar U)F_N(e^{iu\cdot\sigma/2})\bigr)
                       \right]''_{u=0}
       =(S_N^M)^TH_0S_N^M
       =H_0S_N^{2M}.
 \quad}
 \tag{24}
\]

In (24) the action is evaluated on the displayed complete links,
and the derivative uses the original Pauli coordinates. The notation
\(\mathcal S(EF_N(\cdot))\) denotes this substitution into the same
physical gauge action. The transformed linear force is retained as
\(\mathcal S'(0)S_N^M\). Every higher term is the exact value of the
same substituted action. The Pfaffian and the Haar Jacobian are not
silently included in, or discarded from, the gauge Hessian (24).

## 5. The full field-dependent Haar Jacobian

Use left tangent variations \(V_e(t)=e^{tX_e}V_e\), where each \(X_e\)
is a complete Lie-algebra element. Define the local tangent map

\[
 \mathcal D_e X_e=\frac{X_eV_e+V_e^{-1}X_e}{2}.
 \tag{25}
\]

This is the derivative of (15). It is traceless and anti-Hermitian and
has norm at most one on real compact fields. Put
\(L_e=e^{Y_e/2}\). Direct differentiation of all three factors in
(16), followed by left trivialization at its output, gives

\[
 D\Phi_{B_N}
   =\operatorname{Ad}_{L}\,(\mathbf1+\mathcal K B_N\mathcal D),
 \qquad
 \mathcal K_e=
  \frac{\operatorname{Ad}_{L_e^{-1}}+\operatorname{Ad}_{V_e}}2
       \int_0^1\operatorname{Ad}_{e^{tY_e/2}}\,dt.
 \tag{26}
\]

Here \(\operatorname{Ad}_V X=VXV^{-1}\). To check the order of the
factors, the differential of \(L_e\) is
\[
 (dL_e)L_e^{-1}
       =\frac12\int_0^1
               \operatorname{Ad}_{e^{tY_e/2}}(dY_e)\,dt.
\]
The two outside variations in \(L_eV_eL_e\) are this term and its
conjugate by \(L_eV_e\). Factoring out
\(\operatorname{Ad}_{L_e}\) gives (26).

On real fields, all displayed adjoint maps are orthogonal on the
complete Lie algebra. Thus \(\|\mathcal K_e\|\le1\),
\(\|\mathcal D_e\|\le1\), and both row and column norms of
\(\mathcal K B_N\mathcal D\) are at most \(\varepsilon\).
The block diagonal matrix \(\operatorname{Ad}_{L}\) has determinant
one. The complete normalized-Haar Jacobian is therefore

\[
 J_\Phi(V)=\det(\mathbf1+\mathcal K B_N\mathcal D)>0.
 \tag{27}
\]

Continuing the step matrix from \(0\) to \(B_N\) cannot cross a zero
determinant, by the same norm bound. This proves the positive sign
as well as local invertibility used above.

In particular the full logarithm is the absolutely convergent series

\[
 \begin{split}
 \log J_\Phi(V)
  =\sum_{\ell=1}^{\infty}\frac{(-1)^{\ell+1}}{\ell}
   \sum_{e_1,\ldots,e_\ell}
   \operatorname{tr}_{\mathfrak{su}(2)}
      \prod_{j=1}^{\ell}
        [\mathcal K_{e_j}(B_N)_{e_je_{j+1}}\mathcal D_{e_{j+1}}],
 \qquad e_{\ell+1}=e_1 .
 \end{split}
 \tag{28}
\]

The trace is over all three real Lie-algebra tangent directions, so
its operator-norm bound costs three. This is a gauge Jacobian, with
no decomposition of a physical spinor. For \(N_f\) nonforest links,

\[
 |\log J_\Phi(V)|\le
            3N_f[-\log(1-\varepsilon)].
 \tag{29}
\]

The exact finite-composition Jacobian is

\[
 J_{F_N}(V)=\prod_{j=0}^{M-1}
                    J_\Phi(\Phi_{B_N}^{\,j}(V)),\qquad
 J_{F_N}(\mathbf1)=\det(S_N)^M.
 \tag{30}
\]

Every field-dependent term of (28) is retained in (30). In particular
the last constant is not used in place of the full function.

## 6. Complete coarse-analytic bounds, with explicit radius

The first mixed derivative estimates used here are already proved for
the actual local \(H_0\), before any stationary-field support assertion:
see equations (14)–(15) of the
[curved stationary-mean note](../../stage35_followup_20261124/kernel_normalization/curved_stationary_mean.md).
Use its exact constants \(B,J,r_*,s_*\), including

\[
 J=10^6(1+A_1+A_2+A_3+B_3),\qquad
 \rho_0=\min\{s_*/16,(64BJ)^{-1},r_*/(64BJ)\}.
 \tag{31}
\]

Those estimates include all appearances of a shared coarse link and
the complete normalization denominator. At radius \(\rho_0\), the
nonconstant part of \(H_0\) has complete scalar-entry row/column
coefficient norm at most \(1/(64B)\). Passing to the full
three-dimensional block norm costs at most three. Since every term
of the difference has positive coarse degree, at
\(0<\sigma\le\rho_0\)

\[
 \|H_0(a)-H_0(0)\|_{\sigma,{\rm row/column}}
       \le\frac{3\sigma}{64B\rho_0}.
 \tag{32}
\]

The norm sums every coarse Taylor coefficient with weight
\(\sigma^{|\alpha|}\), with the compact real-center bounds supplied
by the cited word estimates. No Cauchy estimate in the number of
coarse variables of the full torus is used.

For the following finite-polynomial calculation set

\[
 R=4(2R_0+3)^4+\frac3{2048B}.
 \tag{33}
\]

The complete coefficient norms of \(P(a)\) and \(P(0)\) at the
indicated radii are at most \(R\). The telescoping identity for
their \(n\)th powers and (9),(32) give

\[
 \|B_N(a)-B_N(0)\|_{\sigma,{\rm row/column}}
 \le\frac{3s\sigma}{2048B\rho_0}
                       \sum_{n=1}^N nR^{n-1}.
 \tag{34}
\]

Choose the explicit, strictly positive, volume-independent radius

\[
 \boxed{\quad
 \sigma_N=\rho_0
   \min\left\{1,
     \frac{128B\varepsilon}
       {3s(1+3\varepsilon)^M\sum_{n=1}^N nR^{n-1}}\right\}.
 \quad}
 \tag{35}
\]

Its consequence, used below, is

\[
 \|B_N(a)-B_N(0)\|_{\sigma_N,{\rm row/column}}
       \le\frac{\varepsilon}{16(1+3\varepsilon)^M}.
 \tag{36}
\]

For clarity, the following coefficient calculation keeps the original
real compact input \(V\) fixed. Let \(u_j\) be the supremum over links
of the complete coefficient norm of
\(\Phi_{B_N(a)}^j(V)-\Phi_{B_N(0)}^j(V)\), and let
\(\tau\) be the right side of (36).
All coefficients at real centers are quaternion matrices.
For such matrices the adjugate is an operator-norm isometry.
Since on \({\rm SL}(2)\) the inverse is the adjugate, the chord
difference has coefficient norm at most \(u_j\).

The corresponding change of \(Y\) has norm at most
\(\tau(1+u_j)+\varepsilon u_j\).
Expanding around its real anti-Hermitian center by the Duhamel series
bounds the complete exponential difference by
\(e^{[\tau(1+u_j)+\varepsilon u_j]/2}-1\).
The two outside exponentials therefore give

\[
 1+u_{j+1}\le
 (1+u_j)\exp[\tau(1+u_j)+\varepsilon u_j].
 \tag{37}
\]

While \(u_j\le1/8\), the exponent is at most \(5/256<1/2\).
Using \(e^t-1\le2t\) on this interval gives

\[
 u_{j+1}\le(1+3\varepsilon)u_j+3\tau,\qquad
 u_j\le\frac{\tau}{\varepsilon}
                   [(1+3\varepsilon)^j-1]\le\frac1{16}
                   \quad(0\le j\le M).
 \tag{38}
\]

The last inequality closes the induction from \(u_0=0\).
In particular the full coefficient norm of every composed group
matrix is at most \(9/8\), and that of its chord has the same upper
bound. The coefficients of \(Y\) are anti-Hermitian Lie-algebra
matrices: the real block coefficients of \(B_N\) preserve the real
Lie algebra. Thus the block and matrix norms used in this calculation
are the same real Lie-algebra norms as in (10).

At each of the \(M\) layers, (10),(36),(38) imply

\[
 \|B_N\|_{\sigma_N,{\rm row/column}}\le2\varepsilon\le1/32,
 \quad \|Y_e\|_{\sigma_N}\le9/256<1/16,
 \quad \|\mathcal D_e\|_{\sigma_N}\le9/8.
 \tag{39}
\]

Adjoint coefficient norms satisfy
\(\|\operatorname{Ad}_{V_e}\|_{\sigma_N}\le(9/8)^2\) and
\(\|\operatorname{Ad}_{e^{tY_e/2}}\|_{\sigma_N}\le e^{1/16}
\le16/15\) for \(|t|\le1\). Substitution in (26) yields

\[
 \|\mathcal K_e\|_{\sigma_N}
 \le\frac12\left(\frac{16}{15}+\frac{81}{64}\right)
              \frac{16}{15}
 =\frac{2239}{1800}<\frac32.
 \tag{40}
\]

Consequently, at every composed layer,

\[
 \boxed{\quad
 \|\mathcal K B_N\mathcal D\|_{\sigma_N,{\rm row/column}}
       \le4\varepsilon\le\frac1{16}.
 \quad}
 \tag{41}
\]

This is the complete coefficient bound, including derivatives of the
map, its scalar Jacobian, and their actual coarse arguments.
It proves a zero-free holomorphic Jacobian in this coefficient domain.
The forward group map is holomorphic there with the original compact
integration domain fixed. A complex inverse of the complete change
is not needed for this assertion.

## 7. Genuine connected Jacobian atoms and their support cost

Expand (30) by (28). At layer \(j\), each displayed factor is evaluated
on \(\Phi_{B_N}^{\,j}(V)\). Each of its actual fine and coarse arguments
lies in a ball of radius at most \((j+1)(NR_0+4)\) about its row link.
Consecutive row links in a trace loop are within \(NR_0\).
Declare the union of these balls, including their coarse endpoint
cells, to be that loop's support. It is connected.

The following conservative enlarged radius pays both full-cell
placements and coarse endpoints:

\[
 D_N=M(NR_0+8)+16,\qquad v_N=4(2D_N+3)^4.
 \tag{42}
\]

A side-three cell has fine-vertex diameter eight, and one additional
coarse endpoint is three fine steps away. The extra sixteen in (42)
covers both counts. Thus a loop of length \(\ell\) has declared
support cardinality at most \(\ell v_N\), measured in coarse cells.
For any specified coarse cell there are at most \(v_N\) possible
row links whose declared local ball can contain it. Periodization
only reduces both cover counts.

If a loop support contains a fixed cell, mark one of its at most
\(\ell\) local balls and cyclically rotate its row links to make that
ball first. This costs at most \(\ell\), cancelling the \(1/\ell\)
in (28). The first row has at most \(v_N\) placements. The remaining
matrix-block sums are bounded by the complete row norm in (41);
the trace costs three. For every positive spatial exponent \(b\)
such that \(4\varepsilon e^{bv_N}<1\), the resulting actual atoms obey

\[
 \boxed{\quad
 \sup_x\sum_{Y\ni x}e^{b|Y|}
       \|(\log J_{F_N})_Y\|_{\sigma_N}
 \le 3Mv_N
       \frac{4\varepsilon e^{bv_N}}
                  {1-4\varepsilon e^{bv_N}}.
 \quad}
 \tag{43}
\]

Every zero-mark coefficient has the same full declared support.
Taking the explicit positive exponent

\[
 b_N=\frac{\log2}{v_N}
 \tag{44}
\]

makes the right side of (43)

\[
 3Mv_N\,\frac{8\varepsilon}{1-8\varepsilon}.
 \tag{45}
\]

Equations (35),(43) are an all-volume complete analytic support theorem
for the **Jacobian** of this actual compact change, at fixed \(N,M\).
They do not assert smallness of that extracted scalar term.

## 8. Exact physical integral and a complete real stability consequence

Use the complete original forest coordinates, retain their normalized
orbit Haar measures, and make the substitution

\[
 U'_e=E_e(\bar U)\,F_N(V)_e,\qquad V_e\in{\rm SU}(2).
 \tag{46}
\]

Left Haar translation by \(E_e\) has unit Jacobian. For every
integrable original density, including every coefficient of its full
Majorana/source polynomial, the exact identity is

\[
 \int\prod_e dH(U'_e)\,\mathcal I(U',\bar U)
  =\int\prod_e dH(V_e)\,
        J_{F_N}(V,\bar U)\,
        \mathcal I(E(\bar U)F_N(V),\bar U).
 \tag{47}
\]

All factors in \(\mathcal I\), including original normalization
constants, physical source contacts, the fine Pfaffian and retained
fermion factors, stay present. In particular
\(\int J_{F_N}\prod_e dH(V_e)=1\), by (47) with \(\mathcal I=1\).
The Jacobian is a correlated density and is not called a product
reference. The variables on the right side have a fixed product Haar
domain; no background-dependent principal-ball boundary is created.

The complete scalar action
\(\mathcal H=\mathcal S-g^2\log\mathcal W_f\) satisfies the earlier
global bound, equation (11) of the zero-centered support note,

\[
 \mathcal H(u)-\mathcal H(0)
 \ge c\sum_e|u_e|^2
       -(F\delta+124416g^2)\sum_{e,a}|u_e^a|.
 \tag{48}
\]

This real inequality uses principal coordinates only as an inequality
device for each output compact link. On their entire principal ball,

\[
 2\|\mathbf1-e^{iu_e\cdot\sigma/2}\|
      \le|u_e|\le
          \pi\|\mathbf1-e^{iu_e\cdot\sigma/2}\|.
 \tag{49}
\]

The upper bound follows from
\(\sin t\ge2t/\pi\) on \(0\le t\le\pi/2\).
Apply (20) with the identity field, in its \(p=1\) and \(p=2\)
versions, and use (2). If \(V_e=\mathbf1\) outside a set \(\Gamma\)
of whole cells, (48),(49) and completing the square give

\[
 \begin{split}
 \frac{\mathcal H(EF_N(V))-\mathcal H(E)}{g^2}
 \ge{}&
  \frac{2c(1-\varepsilon)^{2M}}{g^2}
                  \sum_{e\in\Gamma}\|\mathbf1-V_e\|^2\\
 &-\frac{183\pi^2(F+124416)^2g^2}{2c}
       \left(\frac{1+\varepsilon}{1-\varepsilon}\right)^{2M}
                       |\Gamma|.
 \end{split}
 \tag{50}
\]

Indeed before completing the square the quadratic coefficient is
\(4c(1-\varepsilon)^{2M}\), the linear coefficient is at most
\(\sqrt3\pi(F+124416)g^2(1+\varepsilon)^M\), and a whole cell
contains 244 nonforest links. Hence the constant is
\(244\cdot3/8=183/2\), exactly as in (50).

Only atoms in (43) meeting \(\Gamma\) can change between \(V\) and
identity. Each difference costs at most twice its complete norm.
The full relative Jacobian therefore adds at most

\[
 |\log J_{F_N}(V)-\log J_{F_N}(\mathbf1)|
 \le 6Mv_N\,\frac{8\varepsilon}{1-8\varepsilon}\,|\Gamma|.
 \tag{51}
\]

Subtracting this explicit right side from (50) gives the lower bound
for the complete scalar pullback density relative to its value at
identity, including its full Haar Jacobian. There is no exterior-volume
constant. The estimate is pointwise; a normalized decorated bad-block
integral still needs its exact joining and integration estimate.

If an identity-Hessian product compact reference is introduced after
(46), its one-link density must use
\(\exp[(4/g^2)\operatorname{Tr}V/2]\). The exponent
\((1/g^2)\operatorname{Tr}V/2\) in the separate
[compact-reference theorem](analytic_normalized_compact_reference.md)
has Pauli-coordinate action Hessian \(1/4\). Applying that theorem with
its coupling replaced by \(g/2\) gives the former normalization exactly.
Neither density is silently identified with the other.

## 9. Covariance and the remaining norm problem

The local \(H_0\) transforms by the orthogonal adjoint changes of the
original relative-link frames. Therefore \(B_N\), its action on the
chords, the symmetric group map, its full Jacobian, and its connected
atoms transform covariantly. The complete periodic holonomies and the
original fermionic temporal signs stay in their original factors.

There are now three rigorously separate conclusions:

1. Equations (16)–(24),(46),(47) give an actual finite-depth compact
   change and its true gauge Hessian, with exact scalar normalization.
2. Equations (35),(43) give all-volume analyticity and true connected
   background support of its complete Haar logarithm, at the displayed
   positive but degree-dependent radius and exponent.
3. Equations (50),(51) give an exact complete real compact stability
   bound with a support-volume cost and no exterior-volume term.

The following application estimates are not consequences of these
statements. First, \(v_N\) grows as the fourth power of \(N\) with
\(M\) fixed. At a pinned positive support exponent, the ball assignment
would cost \(e^{b v_N}\); the real row decay in (14) does not overcome
that factor. A claim uniform in the pinned \(b\) needs a genuinely
different path-supported decomposition or a separate fixed-degree
argument. Second, (14) is not its full coarse Taylor coefficient norm;
(35) controls coefficients of the map and Jacobian but does not prove
that the residual remains small at a prescribed coarse radius.
Third, the transformed complete nonlinear action and all decorated
bad/fermion/source interactions must be joined and bounded in one
common norm. The full physical retained normalization and later-depth
admissible family remain separate requirements.

The original compact integral has been changed exactly, with all
these terms present. No C12 or C13 completion points are inferred.

## 10. Exact finite verification

The analytic all-volume statements are the proofs above. The companion
[finite verifier](verify_finite_depth_compact_whitening.py) checks
36 rational convolution cases with \(1\le M,N\le6\), including all
1,872 convolution/residual coefficients, the complete noncommuting
second-order symmetric-map identity, the fourth-power generating
function, and the exact constants \(2239/1800\) and \(183/2\).

Executed successfully:

    python3 -I -B n1/research/stage40_joining_20261124/background/verify_finite_depth_compact_whitening.py

Its [certificate](finite_depth_compact_whitening_certificate.json)
distinguishes these finite exact checks from the all-volume proof.
