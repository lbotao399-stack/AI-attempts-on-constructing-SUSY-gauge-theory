# Linear grouped covariance on intrinsic curved histories

25 November 2026. Human operator: Li Botao (`lbotao399-stack`).
AI author: ChatGPT GPT-6 Astra Pro, delegated agent `closure_research`.
The local gauge/history comparison is the separately attributed contribution
of agent `bottleneck_audit` in [intrinsic_geometry.md](intrinsic_geometry.md).
Task [Issue 92](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/92),
Wilson--Majorana route, unchanged C14 with C15 and B08 interfaces.
Input: `8316bf4e302d1e3c734f433907e174c983628666`.
An independent AI mathematical review is required before acceptance.

The first missing estimate addressed here is the linear-in-group-size
bound for the full conditional covariance on intrinsically curved
histories, independent of a global flat gauge chart. The proof localizes
the norm of the complete nonnormal operator. It never restricts a flat
inverse to a box, and it retains every winding, intermediate history,
Majorana coordinate and source degree.

## 1. Exact matrices and quantitative statement

Keep the notation and normalization of
[curved_grouped_fermion_mean.md](../stage45_20261124/curved_grouped_fermion_mean.md),
equations (1)--(4), and
[grouped_covariance_and_original_sources.md](../stage45_20261124/sources/grouped_covariance_and_original_sources.md).
The starting repeated-free depth is `b=3^j`; a group contains `k>=1`
original normalized blocks, with `L=3^k`. Thus

\[
\begin{split}
Q_{\rm history}&=Q_3(U_{k-1})\cdots Q_3(U_0),\\
\kappa_L&=\frac2{L-1},\\
\mathcal A&=D_b^{\rm cov}(U_0)
              +\kappa_LQ_{\rm history}^{\dagger}Q_{\rm history},\\
\mathcal M&=\kappa_L\sqrt L\,\mathcal A^{-1}Q_{\rm history}^{\dagger}.
\end{split}                                                    \tag{1}
\]

The Gaussian covariance is `A^{-1}C^{-1}` with the full charge matrix
`C` of the source, for which `||C^{-1}||=1`. The curvature stabilizer is canceled with its actual
opposite bilinear before forming (1); every other interaction remains
inside the exact Gaussian expectation. None is omitted by this theorem.

Assume on the integer cover the original fundamental bounds

\[
\begin{split}
\|I-U_{0,p}\|_{\rm op}&\le\varepsilon,\\
\left\|U_{t+1}(x,\mu)
  -U_t(3x,\mu)U_t(3x+\widehat\mu,\mu)
                    U_t(3x+2\widehat\mu,\mu)\right\|_{\rm op}
  &\le\varepsilon,\qquad 0\le t<k.
\end{split}                                                    \tag{2}
\]

Every actual intermediate edge is included in the second line. Arbitrary
global compact holonomies are permitted. Complementary histories remain
in the original compact integral; (2) specifies only this conditional
theorem's domain.

Use exactly the source constants

\[
\sigma=(2^{21}\pi^2)^{-1},\qquad
S_q(e^{-\sigma})=\sum_{z\in\mathbb Z^4}|z|_1^q e^{-\sigma|z|_1},
\qquad q=0,1,2.
                                                               \tag{3}
\]

For completeness, with the existing argument denoted by `t`, the sums
appearing below have the explicit values

\[
\begin{split}
S_0(t)&=\frac{(1+t)^4}{(1-t)^4},\\
S_1(t)&=\frac{8t(1+t)^3}{(1-t)^5},\\
S_2(t)&=\frac{8t(1+t)^2(1+8t+t^2)}{(1-t)^6},
\qquad 0<t<1.
\end{split}                                                    \tag{4}
\]

The following integer is a localization constant, not a normalization
of any field or source:

\[
K=\left\lceil2616\,[4S_1(e^{-\sigma})+8]\right\rceil.
                                                               \tag{5}
\]

Our explicit curvature domain is

\[
\boxed{\qquad
0\le\varepsilon\le
\frac{1}{5232K[8S_1(e^{-\sigma})+8S_2(e^{-\sigma})+288]L^2}.
\qquad}                                                       \tag{6}
\]

For every starting depth and every compatible finite torus, with the
original thermal spin signs, the conclusion is

\[
\boxed{\quad
\|\mathcal A^{-1}\|_{\ell^2\to\ell^2}\le654L,
\qquad
\|\mathcal M\|_{\ell^2\to\ell^2}\le1962\sqrt L.
\quad}                                                        \tag{7}
\]

All twelve internal coordinates at every site are retained in these
norms. The constants are independent of `b`, the volume, the anchor and
the holonomies. The condition is an explicit `epsilon L^2` bound. The
constant in (6) is conservative and is not advertised as optimal.

## 2. A complete partition on fine coordinates

Set the integer fine-coordinate half-width to `r=KL`. For an integer
`n`, use the tent function

\[
\phi_r(n)=\left(1-\frac{|n|}{r}\right)_+,
\qquad
\sum_{n\in\mathbb Z}\phi_r(n)^2
 =1+\frac2{r^2}\sum_{n=1}^{r-1}n^2
 =\frac{2r^2+1}{3r}.
                                                               \tag{8}
\]

Here the positive part applies only to the auxiliary localization
window. Define the real scalar window centered at the integer vector
`z` by

\[
\theta_z(x)=
\left(\frac{3r}{2r^2+1}\right)^2
             \prod_{\mu=0}^3\phi_r(x_\mu-z_\mu).
                                                               \tag{9}
\]

This normalization is solely a partition of unity for the norm proof:

\[
\sum_{z\in\mathbb Z^4}\theta_z(x)^2=1,
\qquad
\sum_z\|\theta_z v\|_2^2=\|v\|_2^2.
                                                               \tag{10}
\]

The support of `theta_z` lies in the complete `l1` ball of radius `4r`
around `z`. It is a window on the fine sites, not a function constant on
each `L^4` cell.

The one-dimensional difference has exactly `2r` nonzero entries of
absolute value `1/r`. Consequently

\[
\frac{\sum_n|\phi_r(n+1)-\phi_r(n)|^2}
     {\sum_n\phi_r(n)^2}
 =\frac{2/r}{(2r^2+1)/(3r)}
 =\frac6{2r^2+1}\le\frac3{r^2}.
                                                               \tag{11}
\]

The other three normalized tensor factors have squared norm one.
For a unit coordinate shift, (11) is therefore the squared norm of
the translated-window difference in the full `ell^2(z)` space.
Telescoping unit shifts along any shortest lattice path and applying
the triangle inequality in that Hilbert space gives

\[
\left(\sum_z|\theta_z(x)-\theta_z(y)|^2\right)^{1/2}
\le\sqrt{\frac6{2r^2+1}}\,|x-y|_1
\le\frac{\sqrt3}{r}|x-y|_1.
                                                               \tag{12}
\]

These are exact sums on all fine coordinates. There is no omitted
internal mode or coarse-site alias.

## 3. Uniform commutator bound for the complete operator

The full covariant Dirac kernel has the pointwise operator bound

\[
\|D_b^{\rm cov}(x,y)\|_{\rm op}
\le4e^{-\sigma|x-y|_1},
                                                               \tag{13}
\]

by the source's twenty-four-path completion. For each fixed
displacement, use (12), then sum the displacement contributions by
the triangle inequality in `ell^2(z,x)`. This gives

\[
\left(\sum_z\|[D_b^{\rm cov},\theta_z]v\|_2^2\right)^{1/2}
\le\frac{4\sqrt3}{r}S_1(e^{-\sigma})\|v\|_2.
                                                               \tag{14}
\]

Every displacement, including the entire long-range tail, is summed
in `S_1`. The argument uses the complete spinor/color block norm.

For the Gram term of the actual composed coisometry, every nonzero
matrix block has norm `L^{-4}`, there are exactly `L^4` such blocks in
each row and column, and the fine endpoints are in the same `L^4` cell.
Their distance is at most `4(L-1)`. At fixed `z,x`, weighted
Cauchy--Schwarz gives the complete inequality

\[
\begin{split}
&\|[Q_{\rm history}^{\dagger}Q_{\rm history},\theta_z]v(x)\|_2^2\\
&\quad\le
\left(\sum_y\|(Q_{\rm history}^{\dagger}Q_{\rm history})(x,y)\|\right)
\sum_y\|(Q_{\rm history}^{\dagger}Q_{\rm history})(x,y)\|
 |\theta_z(y)-\theta_z(x)|^2\|v(y)\|_2^2\\
&\quad=
\sum_y\|(Q_{\rm history}^{\dagger}Q_{\rm history})(x,y)\|
 |\theta_z(y)-\theta_z(x)|^2\|v(y)\|_2^2.
\end{split}                                                    \tag{15}
\]

Sum over `z,x`, apply (12) and use the column sum one. The result is

\[
\left(\sum_z
\|[Q_{\rm history}^{\dagger}Q_{\rm history},\theta_z]v\|_2^2
\right)^{1/2}
\le\frac{4\sqrt3(L-1)}r\|v\|_2.
                                                               \tag{16}
\]

The unchanged lift `kappa_L=2/(L-1)` cancels this factor of `L-1`.
Combining (14) and (16) proves

\[
\begin{split}
\left(\sum_z\|[\mathcal A,\theta_z]v\|_2^2\right)^{1/2}
&\le\frac{\sqrt3}{r}[4S_1(e^{-\sigma})+8]\|v\|_2\\
&<\frac1{1308L}\|v\|_2.
\end{split}                                                    \tag{17}
\]

The strict last inequality follows from `r=KL`, (5) and `sqrt(3)<2`.
In particular no factor growing with the number of internal sites of
a grouped cell appears in this commutator estimate.

## 4. Local comparison and the global singular-value bound

The full flat inverse has norm at most `327L` on every real Bloch
fiber, including the physical zero fibers, by
[grouped_covariance_and_original_sources.md](../stage45_20261124/sources/grouped_covariance_and_original_sources.md),
equations (5)--(10). Its direct integral on the full integer cover
therefore obeys

\[
\|\mathcal A_{\rm free}w\|_2\ge\frac1{327L}\|w\|_2
                                                               \tag{18}
\]

for every complete square-summable field. This is a bound on the full
operator; no boundary condition is introduced on a window.

For each `theta_z v`, use the complete tree gauge at its anchor `z`.
[intrinsic_geometry.md](intrinsic_geometry.md), equation (17), proves
that a vector supported in a ball of radius `4r` has the comparison

\[
\| (\mathcal A^{\rm tree}-\mathcal A_{\rm free})w\|_2
\le4r\varepsilon
 [8S_1(e^{-\sigma})+8S_2(e^{-\sigma})+288]\|w\|_2.
                                                               \tag{19}
\]

The gauge is applied consistently at every actual level root. The
proof retains the twenty-four-path long-range kernel and explicitly
unfolds every intermediate forest; it does not replace the history
coisometry by a forest evaluated only on `U_0`.

Because the output norm is on the whole cover, both the tree gauge
and its inverse preserve that norm. Equations (6), (18), (19) yield

\[
\begin{split}
\|\mathcal A\theta_z v\|_2
&\ge\left(\frac1{327L}-\frac1{1308L}\right)
          \|\theta_z v\|_2\\
&=\frac1{436L}\|\theta_z v\|_2.
\end{split}                                                    \tag{20}
\]

Now take the `ell^2(z)` norm of (20). The actual identity
`A theta_z v = theta_z A v + [A,theta_z]v`, the partition (10), and
the triangle inequality give

\[
\begin{split}
\frac1{436L}\|v\|_2
&\le\left(\sum_z\|\mathcal A\theta_zv\|_2^2\right)^{1/2}\\
&\le\left(\sum_z\|\theta_z\mathcal Av\|_2^2\right)^{1/2}
 +\left(\sum_z\|[\mathcal A,\theta_z]v\|_2^2\right)^{1/2}\\
&\le\|\mathcal Av\|_2+\frac1{1308L}\|v\|_2.
\end{split}                                                    \tag{21}
\]

Thus the complete cover operator satisfies

\[
\boxed{\quad
\|\mathcal Av\|_2\ge\frac1{654L}\|v\|_2.
\quad}                                                        \tag{22}
\]

Initially one can take `v` of finite support; the absolutely summable
kernel extends the inequality by density. This is a singular-value
inequality. No normality, self-adjointness, or Hermitian-part lower
bound for `A` was assumed.

To pass (22) to every compatible finite torus, apply
[cover_quotient_gap.md](../stage35_followup_20261124/gauge/cover_quotient_gap.md)
to the positive full operator `A^dagger A`.
The complete zeroth and first row/column moments and the exact
periodization identity

\[
(\mathcal A^{\dagger}\mathcal A)_{\Omega,\epsilon}
=\mathcal A_{\Omega,\epsilon}^{\dagger}
                          \mathcal A_{\Omega,\epsilon}
                                                               \tag{23}
\]

are proved in [intrinsic_geometry.md](intrinsic_geometry.md),
equations (19)--(22). Here `Omega,epsilon` are exactly that source's
fundamental period box and thermal character, distinct from the
curvature threshold `varepsilon` in (2). All winding sums remain
absolutely convergent. There is no lower bound on a compatible torus
size. The finite matrix is square, so the lower singular bound proves
the inverse bound in (7).

The other inequality in (7) follows without changing the source map:

\[
\|\mathcal M\|
\le\frac{2\sqrt L}{L-1}\,(654L)\,
                       \|Q_{\rm history}^{\dagger}\|
\le1962\sqrt L,
                                                               \tag{24}
\]

because the actual history coisometry has norm one and
`L/(L-1)<=3/2` for `L>=3`.

## 5. A signed current-reference mass interval

For the same full history, add a real scalar reference mass `m` to
the matrix (1). If

\[
|m|\le\frac1{1308L},
                                                               \tag{25}
\]

then `||m A^{-1}||<=1/2`, and the complete resolvent identity gives

\[
\begin{split}
(\mathcal A+mI)^{-1}
 &=\mathcal A^{-1}(I+m\mathcal A^{-1})^{-1},\\
\|(\mathcal A+mI)^{-1}\|
 &\le\frac{654L}{1-654L|m|}\le1308L,\\
\|\kappa_L\sqrt L(\mathcal A+mI)^{-1}
                         Q_{\rm history}^{\dagger}\|
 &\le3924\sqrt L.
\end{split}                                                    \tag{26}
\]

The same inequality holds for a complex scalar `m` of the stated
modulus, provided the transpose/charge conventions are continued in
the original algebraic way. In this paragraph only an operator inverse
bound is asserted for complex `m`.

This is the current auxiliary reference mass. It is not identified
with the interacting microscopic critical mass. Recentring a reference
in the full functional retains its exact opposite mass bilinear,
all induced coefficients and every original-source contact.

## 6. Every original Gaussian source at physical resolution

Take the initial Wilson member `b=1`, group to a terminal spacing
`R=aL`, and retain any finite list of full original rows `F_i(a)`
with their original exterior source weights `rho_i`. Assume exactly
the physically normalized row condition from the source theorem,

\[
\|F_i(a)\|_2\le\sqrt a\,u_i,
\qquad U_{\rm source}=\sum_i\rho_i u_i<\infty.
                                                               \tag{27}
\]

For example `F_i(a;x)=a^{5/2}f_i(ax)` obeys
`||F_i(a)||_2^2=a[a^4 sum_x||f_i(ax)||_2^2]`; arbitrary actual unitary
gauge transports preserve that bound. No field power or source
normalization is changed.

The exact conditional source polynomial, with the source's left-source
sign, is

\[
\exp\!\left[
 \eta^TF\mathcal M\chi
 -\frac12\eta^TF\mathcal A^{-1}C^{-1}F^T\eta\right].
                                                               \tag{28}
\]

Use the existing C10 projective exterior norm with terminal field row
radius `h` and exactly the original source weights `rho_i`. From
(7), (24), (27), the linear exponent has norm at most

\[
1962h\sqrt L\sum_i\rho_i\|F_i(a)\|_2
\le1962h\sqrt{aL}\,U_{\rm source}
=1962h\sqrt R\,U_{\rm source},
                                                               \tag{29}
\]

and the complete contact exponent has norm at most

\[
\frac12(654L)
 \left(\sum_i\rho_i\|F_i(a)\|_2\right)^2
\le327La\,U_{\rm source}^2
=327R\,U_{\rm source}^2.
                                                               \tag{30}
\]

Submultiplicativity of the full exterior norm therefore proves

\[
\boxed{\quad
\|(28)\|_{h,\rho}
\le\exp\!\left[
1962h\sqrt R\,U_{\rm source}
       +327R\,U_{\rm source}^2\right].
\quad}                                                        \tag{31}
\]

This keeps all degrees at once, including every saturation and contact
coefficient. It does not enumerate Wick pairings separately or impose
a source-degree cutoff. Uniformity here keeps both the physical terminal
spacing `R` and the terminal C10 radius `h` fixed; admission of that
radius by the interacting iteration is a separate next-input estimate.
For the signed reference interval (25), (26)
gives the corresponding bound

\[
\boxed{\quad
\|(28)\text{ with the mass-shifted matrices}\|_{h,\rho}
\le\exp\!\left[
3924h\sqrt R\,U_{\rm source}
       +654R\,U_{\rm source}^2\right].
\quad}                                                        \tag{32}
\]

The conditional Pfaffian, the scalar normalization of the composed
block, and every remaining interaction are unchanged factors of the
full identity. They are not divided out or bounded by (31)--(32).
In particular the source factor bound does not assert a bound on the
physically normalized interacting functional.

## 7. Errors at the squared spacing of each history level

The same conclusion permits a larger, geometrically natural history
domain. Take one nonnegative dimensionless bound `varepsilon_*` with

\[
0\le\varepsilon_*\le
\frac{1}{5232K[8S_1(e^{-\sigma})+8S_2(e^{-\sigma})+289]},
                                                               \tag{33}
\]

and assume the complete intrinsic inequalities

\[
\begin{split}
\|I-U_{0,p}\|&\le\frac{\varepsilon_*}{L^2},\\
\left\|U_{t+1}(x,\mu)
  -U_t(3x,\mu)U_t(3x+\widehat\mu,\mu)
             U_t(3x+2\widehat\mu,\mu)\right\|
&\le\frac{\varepsilon_*9^t}{L^2},\qquad 0\le t<k.
\end{split}                                                    \tag{34}
\]

The exact unfolding calculation in
[intrinsic_geometry.md](intrinsic_geometry.md), section 7, retains
the error of every level separately. For (34) its complete
interlevel contribution to the lifted Gram term is

\[
\begin{split}
\frac{32\varepsilon_*}{(L-1)L^2}
\sum_{s=0}^{k-2}(3^{k-1-s}-1)9^s
&=\frac{32\varepsilon_*}{(L-1)L^2}
                         \frac{(L-1)(L-3)}{24}\\
&=\frac{4\varepsilon_*(L-3)}{3L^2}
\le\frac{4\varepsilon_*}{3L}.
\end{split}                                                    \tag{35}
\]

For `k=1` the sum is empty and both exact expressions vanish.
The finest-curvature contribution, with the same window `r=KL`,
is at most

\[
\frac{4K\varepsilon_*}{L}
 [8S_1(e^{-\sigma})+8S_2(e^{-\sigma})+288].
                                                               \tag{36}
\]

Equations (33), (35), (36), and `4/3<=4K` bound the total local
comparison loss by `1/(1308L)`. The partition and commutator are
unchanged. Thus (7), the reference-mass extension (26), and all
original-source bounds (31)--(32) hold also under (33)--(34).

At `R=aL` the two thresholds in (34) are exactly
`varepsilon_*(a/R)^2` and `varepsilon_*(3^t a/R)^2`. This permits each coarse
consistency error at its own squared-spacing scale. It does not
assume that typical interacting histories satisfy these bounds or
replace the required estimate of their complement.

## 8. Scope, exact checks and next estimate

Equations (6)--(7) replace the global-flat-chart restriction on the
linear conditional covariance by an intrinsic curvature/interlevel
condition with an explicit inverse-square threshold. They retain
arbitrary holonomy and every compatible volume. Equations (31)--(32)
are all-degree original Gaussian source consequences in the stated
C10 norm at fixed physical resolution.

This does not import a same-radius bound in the stronger canonical
Taylor/coefficient norm. The support and radius comparison costs in
PR87's [source_norm_obstructions.md](../stage45_mean_row_20261124/sources/source_norm_obstructions.md)
remain. Nor does the larger domain (6) inherit the canonical mean
bound below `1/16` from the earlier, smaller intrinsic domain; (24)
is a differently normalized Hilbert operator estimate.

The remaining physical estimate includes the source-weighted cost of
histories outside the respective domains (2), (6) or (33)--(34), the
compensated scalar and nonlinear output,
the signed denominator, composite renormalization and the interacting
critical trajectory. A pointwise conditional bound supplies none of
those probability or normalization statements. This packet requests
no C14/C15/B08 completion or score change.

The standard-library program
[verify_intrinsic_covariance.py](verify_intrinsic_covariance.py) checks
exact finite instances of the tent sum, difference, translation and
tensor identities, full-cell averaging/commutator cardinalities,
coordinate-path reorderings, complete interlevel counts and the
rational constant budgets. It reports exactly the executed finite
scope. Uniformity in depth, volume and group size follows from the
written proof, not from that finite replay.

Run from the repository root:

```sh
python3 -I -B n1/research/intrinsic_covariance_20261125/verify_intrinsic_covariance.py
```
