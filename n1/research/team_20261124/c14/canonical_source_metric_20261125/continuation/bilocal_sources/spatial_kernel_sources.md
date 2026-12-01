# Complete spatial scalar-kernel sources in the physical Wilson trace

24 November 2026 (America/Los_Angeles). Human operator: Li Botao
(`lbotao399-stack`).
Derivation: ChatGPT GPT-6 Astra Pro, delegated
`quartic_full_space_review` agent. Bounded continuation of
[Issue #14](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/14),
Wilson–Majorana C14; canonical input
`8316bf4e302d1e3c734f433907e174c983628666` and the exact scientific
inputs below. Intended output is the existing PR #80 C14 continuation.
This packet makes no scientific score change.

The new estimate admits complete gauge-covariant spatial scalar kernels,
including noncommuting kernels and colored spatially transported pairs.
It controls their entire source polynomial at arbitrary times with the
original physical denominator. At fixed physical spatial resolution the
bound depends on the trace norm of the scalar kernel, rather than its
number of lattice sites. A local scalar mass source retains its explicit
inverse-cube spacing loss. Temporal colored dressings and conditional
coarse-gauge normalization remain separate problems.

## 1. Exact inputs and original source convention

The proof uses the following immutable sources.

1. [The complete local mass-source theorem, equations (1)–(20)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0990c20ef270141628cdc9ca697c9189cbf3075d/n1/research/intrinsic_covariance_20261125/local_mass_sources.md),
   blob `e6b20fe67c6b3eb77cd533cd5a42bbae62d88544`.
   Its diagonal scalar-site theorem and its mixed-source extension are
   prior results. We extend the spatial kernel; we do not claim those
   existing statements as new.
2. [The exact original source map, equations (4), (8), (9), (22)–(24)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md),
   blob `75324f1cb1179284b54652d2eb2dc8f16e2087a5`.
3. [The original Majorana/coherent convention, equations (2)–(9)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/continuum_20261124/all_slab_majorana_transfer.md),
   blob `e43f6139774cd87ca54f764fa8f9705667c8726c`.
4. [The physical spacetime source convention, equations (10)–(14)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage35_20261124/sources/physical_resolution_transfer_bound.md),
   blob `f80e63cbe3f457d5cfd8ad9bb3bb58cbdbe28d77`.
5. [The exact canonical source Gram matrix](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ab7d5c1ea7550aa66f78f729cc6800caf2927723/n1/research/team_20261124/c14/canonical_source_metric_20261125/proof.md),
   blob `91f50ab3b1ba57f35e02bda2ca5e8f23baaf2db9`.

Keep the complete compact Wilson gauge law, one adjoint Majorana field,
the antiperiodic temporal fermion seam and the integrated temporal gauge
holonomy. The real bare mass satisfies `m > -1`; set `x=1+m` as in
the local mass-source input. On each spatial slice its full coherent
space has `q=6 V_s` modes and

\[
B_m=(m+4)1-\frac12\sum_{i=1}^3(T_i+T_i^\dagger)\ge x1,
\qquad
F_m^{\rm can}=E G E^\dagger,
\qquad
G=\det B_m\,\Gamma(B_m^{-1}).                         \tag{1}
\]

The annihilation pairing `E` is exactly the mass-independent factor in
the first input. `Gamma` is the full exterior second quantization from
the source map. All occupation degrees are retained.

Allow a scalar mass kernel `delta(t;U_t)` between two spatial sites on
the same time slice. It is real symmetric on spatial and adjoint-color
indices, acts as the identity on the full spinor index, and is gauge
covariant at its two endpoints. Its action insertion is exactly

\[
\frac12\sum_{t,\vec x,\vec y}
\lambda(t,\vec x)^T C\,
\delta(t;U_t)_{\vec x\vec y}\lambda(t,\vec y).          \tag{2}
\]

There is no spinor expansion in (2). The same kernel on the two coherent
spinor entries changes `B_m` to `B_m+delta` and leaves `E` unchanged.
This follows directly from the charge matrix and coherent change in
input 3, equation (5); the spatial kernel commutes with the spinor charge
matrix and equals its transpose on the other indices. The canonical
temporal overlap remains one. In particular no mass-dependent hopping
Jacobian accompanies (2).

Use finitely many such kernels `delta_nu(t;U_t)` with independent
commuting external tags `zeta_nu` and nonnegative coefficient weights
`r_nu`. Initially every kernel is positive semidefinite. They need not
commute with each other, `B_m`, or the pairing. Their dependence on
`U_t` is only on the same spatial slice. `Z` below is the original full
physical partition, with all original gauge and Majorana variables
integrated; the kernel sources change only the displayed action (2).

## 2. Exact single-kernel operator norm

The unitary polar factor already used in the local mass-source proof is

\[
U=(F_m^{\rm can})^{-1/2}E G^{1/2},\qquad UU^\dagger=U^\dagger U=1.
                                                               \tag{3}
\]

It is a full-space unitary change, independent of the new kernel.
Exterior second quantization is multiplicative. Therefore, for a
positive kernel `delta`, direct multiplication of the three factors
in (1) gives

\[
\begin{split}
&(F_m^{\rm can})^{-1/2}F_{B_m+\delta}^{\rm can}
                                      (F_m^{\rm can})^{-1/2}\\
&\quad=U\left\{
\det(1+B_m^{-1/2}\delta B_m^{-1/2})\,
\Gamma\!\left[(1+B_m^{-1/2}\delta B_m^{-1/2})^{-1}\right]
\right\}U^\dagger .                                          \tag{4}
\end{split}
\]

Every eigenvalue of the matrix inside the inverse in (4) is at least
one. The full exterior operator in braces has eigenvalues given by
products of every subset of those eigenvalues. Its largest value is
their complete product, attained at the empty occupation; its smallest
value is one, attained at the full occupation. Thus

\[
\begin{split}
&1\le(F_m^{\rm can})^{-1/2}F_{B_m+\delta}^{\rm can}
                                      (F_m^{\rm can})^{-1/2},\\
&\left\|(F_m^{\rm can})^{-1/2}F_{B_m+\delta}^{\rm can}
                                      (F_m^{\rm can})^{-1/2}\right\|
=\det(1+B_m^{-1/2}\delta B_m^{-1/2})\le\det(1+\delta/x).
                                                               \tag{5}
\end{split}
\]

The last comparison follows by applying `B_m^{-1}<=x^{-1}1` inside
`delta^(1/2) B_m^(-1) delta^(1/2)`, using the determinant identity
`det(1+AB)=det(1+BA)`. Equations (4)–(5) alone are not a statement
about the absolute sum of Taylor coefficients. We next prove the
required coefficientwise version.

## 3. Noncommuting kernels: coefficientwise order and determinant budget

At a fixed spatial link configuration, factor each positive kernel
as a finite sum of column outer products. This factorization is only
an identity for the source kernel. It neither changes the integrated
field nor omits any occupation sector. Give each column a separate
commuting tag temporarily. For an ordered list of selected columns,
the source coefficient is the product of their annihilation rows,
then the full `F_m^can`, then the adjoint row product in reverse order.
The two reordering signs cancel exactly as in input 1, equation (4).
Every such coefficient is positive.

The full half-conjugated rows have Gram matrix `B_m^(-1)` by input 1,
equation (6). For any selected column list, their squared product norm
is at most the determinant of the corresponding Gram matrix. To see
this directly, successively subtract combinations of earlier rows;
terms containing a repeated annihilator vanish. The product is the
product of orthogonalized annihilation rows, whose squared norm is at
most the product of their squared row lengths. That product equals the
Gram determinant. Singular lists give zero on both sides.

Sum this bound over the selected columns with the prescribed number
from each kernel. The principal-minor expansion of a determinant,
equivalently Cauchy–Binet, gives the exact scalar budget. For every
multiindex `(k_nu)`,

\[
\begin{split}
0\le{}&[\prod_\nu\zeta_\nu^{k_\nu}]
                    F_{B_m+\sum_\nu\zeta_\nu\delta_\nu}^{\rm can}\\
\le{}&\left([\prod_\nu\zeta_\nu^{k_\nu}]
 \det\!\left[1+B_m^{-1/2}
             \Bigl(\sum_\nu\zeta_\nu\delta_\nu\Bigr)B_m^{-1/2}\right]
       \right)F_m^{\rm can}\\
\le{}&\left([\prod_\nu\zeta_\nu^{k_\nu}]
             \det\!\left[1+x^{-1}\sum_\nu\zeta_\nu\delta_\nu\right]
       \right)F_m^{\rm can}.                                  \tag{6}
\end{split}
\]

The last comparison holds coefficient by coefficient: each selected
column Gram matrix increases under `B_m^(-1)<=x^(-1)1`, hence so does
its determinant. This reasoning needs no commutation of the kernels.
All degrees through `q` on the slice occur. The degree-`q` coefficient
retains all `2q=12V_s` Majorana generators.

The first scalar budget in (6) is in fact the exact operator norm of
that normalized coefficient. Under the unitary (3), the half-conjugated
annihilators are the ordinary rows `B_m^(-1/2)c`. Their row product
followed by its adjoint acts on the empty occupation with eigenvalue
equal to its Gram determinant. Every selected-column term has the
same empty vector. Summing the terms therefore proves

\[
\begin{split}
&\left\|(F_m^{\rm can})^{-1/2}
 \left([\prod_\nu\zeta_\nu^{k_\nu}]
 F_{B_m+\sum_\nu\zeta_\nu\delta_\nu}^{\rm can}\right)
 (F_m^{\rm can})^{-1/2}\right\|\\
&\quad=[\prod_\nu\zeta_\nu^{k_\nu}]
 \det\!\left[1+B_m^{-1/2}
       \Bigl(\sum_\nu\zeta_\nu\delta_\nu\Bigr)B_m^{-1/2}\right].
                                                               \tag{6a}
\end{split}
\]

All these slice norms are attained on the same `U|empty>` vector.
This equality is before the gauge supremum; it asserts no saturation
of the later physical time-word trace.

For a positive matrix, its trace norm `||delta||_1` is its trace;
in general the trace norm is `Tr sqrt(delta^dagger delta)`. Hadamard's
Gram determinant bound and the sum over selected columns give

\[
[\prod_\nu\zeta_\nu^{k_\nu}]
 \det\!\left[1+x^{-1}\sum_\nu\zeta_\nu\delta_\nu\right]
\le\prod_\nu\frac{(\operatorname{Tr}\delta_\nu/x)^{k_\nu}}{k_\nu!}.
                                                               \tag{7}
\]

The factorials come from expanding all ordered column lists before
discarding repeated selections; they are not extra source
normalizations. They agree with the original exponential in (2).

## 4. Physical time words and the gauge supremum

Take the actual transfer with the fixed mass `m`. On its physical
Hilbert space, the coefficient version of (6) has the form
`T^(1/2) C_t T^(1/2)` with `||C_t||` bounded by the corresponding
scalar coefficient budget. Its construction as a bounded quadratic
form does not assume a bounded inverse for `T`; input 1, equation
(11), supplies the explicit range argument. Every coefficient of
(2) is gauge invariant before forming the physical trace.

Cycle the half powers in the exact coherent time word. Schatten
Hölder gives the product of coefficient budgets times
`Tr_physical T^(N_t)=Z(m)`. This is the same denominator as the
original signed Majorana integral. No positivity of a product of
three noncommuting insertions is required. Odd ordering and contacts
are handled by the original source map, not by replacing this trace
with a product of slice eigenvalues.

For general gauge-dependent kernels use (7) and take the supremum
separately for each trace norm. Summing the complete source polynomial
proves

\[
\boxed{\quad
\sum_{(k_\nu)}\prod_\nu r_\nu^{k_\nu}
\left|[\prod_\nu\zeta_\nu^{k_\nu}]
\frac{Z(m+\sum_\nu\zeta_\nu\delta_\nu)}{Z(m)}\right|
\le
\exp\!\left[
\frac1{1+m}\sum_{t,\nu}r_\nu
             \sup_{U_t}\operatorname{Tr}\delta_\nu(t;U_t)
\right].\quad}                                                \tag{8}
\]

External tags may be shared across times. Multiplication of their
polynomials and the triangle inequality give exactly the same bound.
All finite volume, temporal period, positive Wilson coupling and
real masses `m>-1` are allowed.

There is a sharper determinant envelope under a precise extra
condition. Suppose, at each time, there is **one common** unitary
matrix `O_t(U_t)` for all source tags such that

\[
\delta_\nu(t;U_t)=O_t(U_t)\delta_\nu^0(t)O_t(U_t)^\dagger,
                                                               \tag{9}
\]

where the complete positive matrices `delta_nu^0(t)` are independent
of the gauge links. In the physical scalar examples below `O_t` is
real orthogonal on color and spatial indices and leaves spinor
indices unchanged. The final determinant polynomial in (6) is then
independent of `U_t`, including each mixed coefficient. Consequently

\[
\boxed{\quad
\sum_{(k_\nu)}\prod_\nu r_\nu^{k_\nu}
\left|[\prod_\nu\zeta_\nu^{k_\nu}]
\frac{Z(m+\sum_\nu\zeta_\nu\delta_\nu)}{Z(m)}\right|
\le\prod_t\det\!\left[1+\frac1{1+m}
                            \sum_\nu r_\nu\delta_\nu^0(t)\right].
\quad}                                                        \tag{10}
\]

Separate diagonalizations of the kernels are insufficient for (9).
For general gauge dependence one may also retain, at each time, the
sum of the separate coefficientwise suprema in (6). One must not
replace that sum by the supremum of its whole polynomial. Equation
(8) avoids that invalid exchange.

## 5. Complete original linear sources, including every contact

Retain any finite list of the physically normalized, individually
slice-physical rows from input 4, with the exact original seminorms
`||f_j||_(a,1;2,infinity)` and exterior weights `rho_j`. Their mass
dependence is held fixed. The spacetime field is

\[
\Phi_{j,a}=a^{5/2}\sum_{t,\vec x}
                 f_j(t,\vec x;U_t)\lambda(t,\vec x),\qquad
\|f_j\|_{a,1;2,\infty}
=a\sum_t\sup_{U_t}
       \left(a^3\sum_{\vec x}\|f_j(t,\vec x;U_t)\|^2\right)^{1/2}.
                                                               \tag{11}
\]

At a coincident time, first normal order the **complete original**
Grassmann polynomial. The exact coefficient map of one term, with
all inherited signs, is

\[
[\prod_\nu\zeta_\nu^{k_\nu}]
F_{B_m+\sum_\nu\zeta_\nu\delta_\nu}^{\rm can}
 [\psi_{i_1}\cdots\psi_{i_r}\bar\psi_{j_1}\cdots\bar\psi_{j_s}]
=c_{i_1}\cdots c_{i_r}
 \left([\prod_\nu\zeta_\nu^{k_\nu}]
 F_{B_m+\sum_\nu\zeta_\nu\delta_\nu}^{\rm can}\right)
 c_{j_1}^\dagger\cdots c_{j_s}^\dagger .                        \tag{12}
\]

This follows by differentiating the exact coherent integral before
performing its finite Berezin integrations. The exponent of the
bilinear kernel is even, so no additional interchange sign is
introduced. No source row or hopping normalization is differentiated.

After conjugation by `(F_m^can)^(-1/2)`, the middle coefficient in
(12) has the bound (6), coefficient by coefficient. Each outer
annihilation or creation row has its original `B_m^(-1)` Gram bound,
at most `(1+m)^(-1/2)` times its Euclidean row norm. Split each
original Majorana row into its two coherent halves only inside this
finite calculation; the sum of their norms is at most `sqrt(2)`
times the full row norm. The exact joint insertion therefore costs
`sqrt(2/(1+m))` per original row times the same scalar coefficient
budget as (6). This is a proof for the joint contact map, not an
estimate of a product of separately mapped coincident fields.

Apply the density-centered transfer word from input 2 to (12), then
expand all original time smears as in input 4. For the complete mixed
source polynomial, the right sides of (8) and (10), respectively,
are multiplied by

\[
\boxed{\quad
\prod_j\left(1+\sqrt{\frac2{1+m}}\,
                       \rho_j\|f_j\|_{a,1;2,\infty}\right).
\quad}                                                        \tag{13}
\]

This sums every available exterior-source subset and every scalar
kernel degree. It retains fully saturated coefficients even at gauge
backgrounds with zero vacuum Pfaffian. The proof has never divided
by a background Pfaffian. Spatial colored rows occurring inside the
gauge-invariant bilinear (2) are allowed; arbitrary unequal-time
colored linear factors with temporal dressings are not supplied by
this argument.

For a real symmetric kernel of either sign, split it algebraically
as `(|delta|+delta)/2-(|delta|-delta)/2`, with
`|delta|=sqrt(delta^2)`. Apply the proved positive-kernel coefficient
bound before identifying the two external tags with opposite signs.
The triangle inequality proves (8) with
`Tr delta_nu` replaced by `||delta_nu||_1`, and retains (13).
All original coefficients, including their signs, remain in the
functional. This is a bound on them, not a modified source.

## 6. Physical scalar kernels: the exact spacing calculation

For an original physical scalar kernel `j(t;vec x,vec y;U_t)` the
time integral and two spatial integrals have weight `a^7`. Each
physical Majorana field is `a^(-3/2) lambda`. Thus (2) represents
exactly this physically smeared quadratic when

\[
\begin{split}
&\frac{a^7}{2}\sum_{t,\vec x,\vec y}
 [a^{-3/2}\lambda(t,\vec x)]^T C\,
 j(at;a\vec x,a\vec y;U_t)
 [a^{-3/2}\lambda(t,\vec y)]\\
&\qquad=\frac12\sum_{t,\vec x,\vec y}
 \lambda(t,\vec x)^TC\,[a^4 j(at;a\vec x,a\vec y;U_t)]
 \lambda(t,\vec y),\qquad \delta(t)=a^4j(at).                  \tag{14}
\end{split}
\]

The matrix trace in the coherent norm includes both coherent spinor
entries and every adjoint color. Homogeneity of the trace norm gives
the exact budget

\[
\sum_t\sup_{U_t}\|\delta(t;U_t)\|_1
=a\sum_t\sup_{U_t}\|a^3j(at;U_t)\|_1.                       \tag{15}
\]

Therefore (8), (13) are uniform in the cutoff whenever the right
side of (15), and the original linear seminorms (11), have uniform
finite bounds. This is an explicit `L1` time / trace-norm spatial
condition on the **source**, not a hypothesis on a truncated field.
It allows the full spatial kernel to have arbitrary rank.

Here is an exact gauge-covariant example that fixes its normalization.
At a slice choose spatial paths from a common root to every spatial
site. Let `O_t(vec x)` be their actual adjoint parallel transports,
with their original path order. For a real physical profile `f`, take

\[
j(at;a\vec x,a\vec y;U_t)
=f(at,a\vec x)f(at,a\vec y)
        O_t(\vec x)O_t(\vec y)^T .                            \tag{16}
\]

The transported root color is fully contracted in (2), so (16) is
gauge covariant at its endpoints and the source is gauge invariant.
The common root transformation cancels. Its spinor action is the
identity. At each time the matrix has the six identical nonzero
eigenvalues `a^4 sum_vecx f(at,a vecx)^2` after multiplication by
`a^4`, with every other source-kernel eigenvalue zero. All those
other physical field coordinates are still integrated with the
unchanged density. Equation (10) becomes

\[
\prod_t\left[
1+\frac{ra}{1+m}
           \left(a^3\sum_{\vec x} f(at,a\vec x)^2\right)
\right]^6
\le
\exp\!\left[
\frac{6r}{1+m}\,a^4\sum_{t,\vec x}f(at,a\vec x)^2
\right].                                                     \tag{17}
\]

Each factor includes every scalar degree from zero through six in
the smeared bilinear. Its twelve smeared Majorana rows are linear
combinations of the original field; all `12V_s` original Majorana
generators on the slice remain in the unchanged density and are
integrated. Multiple profiles in the same spatial transport frame obey
the full mixed determinant in (10), even when their rank-one
spatial kernels do not commute. Different frames still obey (8).

For comparison the original **local** physical mass source has
`delta(t)_(vecx,vecy)=a j(at,a vecx) delta_(vecx,vecy)`. Its coherent
trace-norm budget is exactly

\[
\sum_t\|\delta(t)\|_1
=6a\sum_{t,\vec x}|j(at,a\vec x)|
=\frac6{a^3}\left(a^4\sum_{t,\vec x}|j(at,a\vec x)|\right).
                                                               \tag{18}
\]

The trace-norm theorem preserves this loss. It supplies neither a
vacuum subtraction nor a local scalar-composite counterterm.

## 7. A physical complex-source neighborhood and remaining scope

The constant scalar-source coefficient equals one. Subtracting it
from (8) proves that the original physical source-deformed partition
has no zero whenever

\[
\frac1{1+m}\sum_{t,\nu}|\zeta_\nu|
       \sup_{U_t}\|\delta_\nu(t;U_t)\|_1<\log2.                \tag{19}
\]

Its normalized mixed-source coefficients can then use the additional
denominator factor

\[
\left[
2-\exp\!\left(
\frac1{1+m}\sum_{t,\nu}|\zeta_\nu|
       \sup_{U_t}\|\delta_\nu(t;U_t)\|_1\right)
\right]^{-1}.                                                 \tag{20}
\]

Under (9), the determinant product in (10) may replace the exponential
in (19)–(20), with the same strict threshold two. Equations (15)–(17)
give a cutoff-independent neighborhood for the stated fixed physical
spatial kernels, including a signed bare mass interval bounded away
from `m=-1`.

This is a full-degree same-measure theorem on an enlarged source
class. It does not show that the interacting critical trajectory lies
in the prescribed mass interval, and it does not produce a nonzero
Ward-probe determinant or a lower bound for its mass response.
Joint spacetime gauge spectators, temporal colored dressings,
the actual retained coarse-gauge conditional norm, and unsmeared
physical local composite renormalization remain open. The full C14
acceptance statement is therefore not completed.

The disjoint lanes in Issues #90 and #91 respectively concern
temporal clover/minors and mixed rough histories; no theorem in those
lanes is claimed here. The source field and compact action throughout
this note are the original complete Wilson–Majorana ones.

## 8. Arbitrary full-spinor spatial quadratic kernels

The exponential trace-norm estimate has a direct extension to every
spinor channel of a spatial quadratic source. In this section alone,
allow `delta_nu(t;U_t)` to act on the complete original Majorana
spinor, color and spatial indices. Require exactly

\[
(C\delta_\nu(t;U_t))^T=-C\delta_\nu(t;U_t),                    \tag{21}
\]

the original gauge covariance at both endpoints, and dependence only
on the spatial links of its own time slice. The matrices may be
complex and need not have a sign. Their source insertion is still
the full quadratic (2), with its factor one half. This changes the
observable polynomial; the base Wilson density and physical
denominator remain those at the real mass `m>-1`.

At a fixed gauge configuration, the singular-value expansion writes
`C delta_nu` as a sum of column-row outer products whose products of
row norms sum exactly to `||C delta_nu||_1`. It is an identity for the
source coefficient matrix, and imposes no condition on any integrated
field. The source map of the product of `2k` complete Majorana rows
is bounded by `(2/(1+m))^k` times their row norms, by the contact
calculation preceding (13). The `k` quadratic insertions each have
their original factor `1/2`; their exponential has `1/k!`.
For several kernel tags, expansion of the same finite exponential
therefore proves coefficient by coefficient

\[
\begin{split}
&\left\|\widehat{
[\prod_\nu\zeta_\nu^{k_\nu}]
\exp\!\left[-\frac12\sum_\nu
                 \zeta_\nu\lambda^T C\delta_\nu\lambda\right]
}\right\|\\
&\qquad\le
\prod_\nu\frac1{k_\nu!}
 \left(\frac{\|C\delta_\nu\|_1}{1+m}\right)^{k_\nu}.
                                                               \tag{22}
\end{split}
\]

The hat is exactly the original complete coincident insertion map
of input 2, equation (9). It is applied after forming the whole
Grassmann polynomial. Its source factorization need not be gauge
invariant term by term; the complete coefficient in (22) is gauge
invariant and hence acts on the original physical Hilbert space.
No intermediate charged trace has been introduced.

The same physical time-word argument proves that the normalized
complete exterior/scalar coefficient sum, with the original linear
sources included, is bounded by

\[
\boxed{\quad
\exp\!\left[
\frac1{1+m}\sum_{t,\nu}r_\nu
                  \sup_{U_t}\|C\delta_\nu(t;U_t)\|_1
\right]
\prod_j\left(1+\sqrt{\frac2{1+m}}\,
                  \rho_j\|f_j\|_{a,1;2,\infty}\right).
\quad}                                                        \tag{23}
\]

All allowed scalar degrees and all exterior subsets are included.
In particular (23) applies when the quadratic source contains
pairing channels in coherent variables; no mass-shift interpretation
or positivity of its deformed slice density is used. Only the base
density is positive. The inherited charge matrix obeys `C^dagger C=1`,
so `||C delta||_1=||delta||_1` on the full Majorana space.

With the original physical scaling `delta(t)=a^4 j(at)`, the complete
spinor trace-norm budget is exactly

\[
\sum_t\sup_{U_t}\|C\delta(t;U_t)\|_1
=a\sum_t\sup_{U_t}\|a^3 Cj(at;U_t)\|_1.                      \tag{24}
\]

A uniform bound on (24) supplies the same physical complex-source
neighborhood (19)–(20), with this full-spinor trace budget. For the
scalar kernels of sections 1–7 the full Majorana trace norm is twice
their coherent trace norm, so (8) is sharper by a factor two in the
exponent; the determinant identities (4)–(6a), (10) remain specific
to that scalar subclass. No determinant formula for arbitrary spinor
quadratic sources is inferred from (23).

## 9. Verification

The companion `verify_spatial_kernel_sources.py` tests noncommuting
positive source kernels in a complete six-mode Fock algebra, with
nonzero pairing. It checks the original coefficient signs, every
source degree through full twelve-generator saturation, the mixed
determinant budget, and noncommuting time words. This is a finite
algebraic specimen, not a Wilson gauge ensemble or a proof of
cutoff uniformity. The uniform statement is the analytic proof
(1)–(24). The full-spinor corollary uses the complete coincident-row
bound and the displayed exponential coefficient arithmetic; the
finite kernel specimen is not relabeled as an additional full-spinor
or physical gauge calculation. The certificate records only checks
actually executed.
