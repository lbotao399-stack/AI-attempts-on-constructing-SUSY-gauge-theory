# Full density derivatives and propagated current commutators

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension.
Input PR #238: d2523fc3f19e31023578dde473d782831036443c;
tree 8f6df1afea6e9bf41b6636f923acabc8a212c36f.
Original Wilson–Majorana B08.3, Issue 149, task cliff40-15.

The full original canonical density obeys
\[
\left\|(F_m^{\mathrm{can}})^{-1}D_i^jF_m^{\mathrm{can}}\right\|
=\left\|(D_i^jF_m^{\mathrm{can}})(F_m^{\mathrm{can}})^{-1}\right\|<157.
\tag{1}
\]
Its complete propagated electric commutator has the exact kernel below,
with four-output coefficient bound
\[
9N^3\left(12+\frac{314}{\beta_N}\right)\sqrt{23}<1494N^3.
\tag{2}
\]
Both density/source derivatives and every original cubic coefficient
remain. The corresponding magnetic coefficient is bounded by
\(34N^{3/2}\). These are complete kernel coefficient bounds. They do
not compare the propagated commutators in the actual electric derivative
norm, and do not establish positive transition-band domination.

The author derived the full ordered kernel and density derivative.
The coordinating author /root independently checked the kernel
orientation and suggested combining determinant and exterior
derivatives in the ordered-hole form. The author applied the full
linear canonical anticommutation norm to obtain 157. The coordinator
sharpened the derivative-source estimate using its two original orders.
Distinct review is recorded separately.

## 1. Original complete operators

Keep
\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,\quad
\beta_N=4\log N,\quad J=\lceil64\log N\rceil-2.
\tag{3}
\]
The [complete transfer](inputs/actual_current_logarithmic_normalization.md)
and [temporal-clover identity](inputs/complete_temporal_clover_commutator.md)
give
\[
\begin{aligned}
T&=(vF_m^{\mathrm{can}})^{1/2}K(vF_m^{\mathrm{can}})^{1/2},\\
T_{\chi^E_a}
&=T\left[\frac1{\beta_N}\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
(F_m^{\mathrm{can}})^{-1/2}
\{D_i^j,F_m^{\mathrm{can}}[\lambda_b^j(x)]\}
(F_m^{\mathrm{can}})^{-1/2}\right]T,\\
T_{\chi^B_a}
&=T\left[(F_m^{\mathrm{can}})^{-1/2}
F_m^{\mathrm{can}}\!\left[\sum_x\chi^B(x)\right]_a
(F_m^{\mathrm{can}})^{-1/2}\right]T,\\
D_i^j&=L^j_{(x,i)}+R^j_{(x-e_i,i)}.
\end{aligned}
\tag{4}
\]
“Complete electric middle” and “complete magnetic middle” below refer
to these entire bracketed expressions. They do not name new sources.

The exact source orders remain
\[
F_m^{\mathrm{can}}[\psi]=cF_m^{\mathrm{can}},\qquad
F_m^{\mathrm{can}}[\bar\psi]=F_m^{\mathrm{can}}c^\dagger,\qquad
\lambda=(\epsilon\bar\psi^T,\psi)^T .
\tag{5}
\]
All \(6N^3\) canonical modes, every occupation and all four output
spinor values are retained. Equations first act on smooth full-Fock
gauge sections. Their differentiated Wilson kernels extend to bounded
operators at fixed \(N,m\). The fully contracted currents preserve the
physical Hilbert space; an individual colored summand need not.
No inverse transfer operator is used.

## 2. Exact ordered logarithmic derivative

The original [full Gaussian factorization](inputs/source_transfer_theorem.md),
with the canonical normalization of the [complete-current theorem](inputs/actual_current_logarithmic_normalization.md), is
\[
F_m^{\mathrm{can}}
=e^{-c^TA_{\mathrm{can}}c/2}\,
\det B_m\,\Gamma(B_m^{-1})\,
e^{-c^\dagger A_{\mathrm{can}}^\dagger(c^\dagger)^T/2}.
\tag{6}
\]
Here \(\Gamma\) is the original exterior-power action on every
occupation. Its full one-particle matrices satisfy
\[
\begin{aligned}
B_m&=(m+4)I-\tfrac12\sum_{k=1}^3(T_k+T_k^\dagger),
& B_m&\succeq(1+m)I,\\
A_{\mathrm{can}}
&=\tfrac i2\sum_{k=1}^3(\epsilon\sigma_k)(T_k-T_k^\dagger),
&\|A_{\mathrm{can}}\|&\le3 .
\end{aligned}
\tag{7}
\]
Each complete endpoint derivative in (4) is supported on
\(x-e_i,x,x+e_i\), including both coherent spinor positions and all
three colors. Each differentiated link contributes a norm-one
adjoint generator with coefficient \(1/2\). Hence
\[
\begin{gathered}
\operatorname{rank}(D_i^jB_m),\
\operatorname{rank}(D_i^jA_{\mathrm{can}})\le18,\\
\|D_i^jB_m\|,\ \|D_i^jA_{\mathrm{can}}\|\le1,\qquad
\|D_i^jB_m\|_1,\ \|D_i^jA_{\mathrm{can}}\|_1\le18 .
\end{gathered}
\tag{8}
\]
The subscript 1 is the sum of singular values of the complete
one-particle matrix. Entries outside those three sites are exactly
zero because the original shifts join nearest neighbors. No mode
has been removed from the density.

The trace in the next equation contracts all \(6N^3\) one-particle
indices, leaving the displayed canonical operators in their order.
Differentiating every factor of (6) gives
\[
\boxed{\begin{aligned}
&(F_m^{\mathrm{can}})^{-1}D_i^jF_m^{\mathrm{can}}\\
={}&-\frac12
\left[B_m^{-1}\big(c-A_{\mathrm{can}}^\dagger(c^\dagger)^T\big)\right]^T
(D_i^jA_{\mathrm{can}})
\left[B_m^{-1}\big(c-A_{\mathrm{can}}^\dagger(c^\dagger)^T\big)\right]\\
&+\operatorname{tr}_{6N^3}\!\left[
(D_i^jB_m)B_m^{-1}
\big(c-A_{\mathrm{can}}^\dagger(c^\dagger)^T\big)c^\dagger
\right]\\
&-\frac12c^\dagger
(D_i^jA_{\mathrm{can}}^\dagger)(c^\dagger)^T .
\end{aligned}}
\tag{9}
\]
Indeed the determinant derivative and exterior derivative, before
the right pairing conjugation, combine exactly as
\[
\operatorname{tr}(B_m^{-1}D_i^jB_m)
-c^\dagger(D_i^jB_m)B_m^{-1}c
=\operatorname{tr}_{6N^3}\!\left[(D_i^jB_m)B_m^{-1}cc^\dagger\right].
\]
The right pairing conjugation sends \(c\) to
\(c-A_{\mathrm{can}}^\dagger(c^\dagger)^T\) and leaves \(c^\dagger\)
fixed. This proves the ordered-hole line in (9), including its scalar
contact. The left pairing derivative also undergoes the full exterior
conjugation, yielding both displayed \(B_m^{-1}\) factors.
Annihilation bilinears commute with each other, as do creation
bilinears, so these derivatives introduce no omitted commutator.

For a complete linear canonical row, its operator norm is bounded
by the Euclidean norm of its coefficient row. The original
anticommutation relation therefore gives
\[
\|(I,-A_{\mathrm{can}}^\dagger)\|\le\sqrt{10}.
\]
A singular-value expansion of each coefficient in (9), preserving
all canonical orders, proves
\[
\begin{aligned}
\left\|(F_m^{\mathrm{can}})^{-1}D_i^jF_m^{\mathrm{can}}\right\|
&\le\frac{90}{(1+m)^2}+\frac{18\sqrt{10}}{1+m}+9\\
&<90\left(\frac{2592}{2591}\right)^2
+\frac{288}{5}\frac{2592}{2591}+9\\
&=\frac{5259577581}{33566405}<157 .
\end{aligned}
\tag{10}
\]
The strict step uses \(\sqrt{10}<16/5\). The adjoint proves the
other order in (1). This inverse is only the positive one-slice
canonical density. No many-time Pfaffian is divided out, including
on its singular charts.

## 3. Both exact commutator kernels

In this section \(U,V\) are the two complete original spatial gauge
fields; a derivative carrying their label acts on that entire
argument. The full scalar convolution is
\[
K(U,V)=\prod_\ell
\exp\!\left[-\beta_N+
\frac{\beta_N}{2}\operatorname{tr}_{\mathbf2}(U_\ell^{-1}V_\ell)\right].
\tag{11}
\]
Bi-invariance gives the exact relation and bounds
\[
D_{i,U}^jK=-D_{i,V}^jK,\qquad
|D_{i,U}^j\log K|\le\beta_N,\qquad
|D_i^j\log v|\le4\beta_N .
\tag{12}
\]
For the last bound each of the two endpoint links occurs in four
spatial plaquettes; each full plaquette trace derivative has
magnitude at most \(1/2\).

The full electric commutator kernel is exactly
\[
\boxed{\begin{aligned}
&\frac{(v(U)F_m^{\mathrm{can}}(U))^{-1/2}}{K(U,V)}
[T,\text{complete electric middle in (4)}]_a(U,V)
(v(V)F_m^{\mathrm{can}}(V))^{-1/2}\\
={}&\frac1{\beta_N}\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}\Bigg[
2(D_{i,U}^j\log K)
\left(F_m^{\mathrm{can}}[\lambda_b^j(x)](V)
 (F_m^{\mathrm{can}}(V))^{-1}
-(F_m^{\mathrm{can}}(U))^{-1}
 F_m^{\mathrm{can}}[\lambda_b^j(x)](U)\right)\\
&\quad-\frac{
D_{i,V}^j\left(v(V)F_m^{\mathrm{can}}[\lambda_b^j(x)](V)\right)}
{v(V)}(F_m^{\mathrm{can}}(V))^{-1}\\
&\quad-(F_m^{\mathrm{can}}(U))^{-1}
\frac{D_{i,U}^j\left(v(U)F_m^{\mathrm{can}}[\lambda_b^j(x)](U)\right)}
{v(U)}
\Bigg].
\end{aligned}}
\tag{13}
\]
These divisions use only scalar \(v,K>0\) and positive finite
canonical matrices; no convolution inverse or representation
restriction is made.

For a direct orientation check, integrate the right electric
anticommutator by parts. It gives minus twice the right derivative
of \(K\) times the source and minus the derivative of the entire
source coefficient. The second commutator term differentiates the
left kernel and its entire source coefficient. The first identity
in (12) produces the right-divided \(V\) source minus the
left-divided \(U\) source in (13). Both full source-derivative
terms retain their minus signs. Neither order in (5) is exchanged.

The magnetic kernel is exactly
\[
\boxed{\begin{aligned}
&\frac{(v(U)F_m^{\mathrm{can}}(U))^{-1/2}}{K(U,V)}
[T,\text{complete magnetic middle in (4)}]_a(U,V)
(v(V)F_m^{\mathrm{can}}(V))^{-1/2}\\
={}&F_m^{\mathrm{can}}\!\left[\sum_x\chi^B(x)\right]_a(V)
(F_m^{\mathrm{can}}(V))^{-1}
-(F_m^{\mathrm{can}}(U))^{-1}
F_m^{\mathrm{can}}\!\left[\sum_x\chi^B(x)\right]_a(U).
\end{aligned}}
\tag{14}
\]
The complete shifted kernel is (13) plus one half of (14), with all
original coefficients. The actual marked commutators separately obey
\[
\begin{aligned}
[T,T_{\chi^E_a}]&=T[T,\text{complete electric middle in (4)}]_aT,\\
[T,T_{\chi^B_a}]&=T[T,\text{complete magnetic middle in (4)}]_aT .
\end{aligned}
\tag{15}
\]
All exterior transfers and intervening densities remain in these
identities.

## 4. Quantitative complete-column estimates

The exact divided source orders are
\[
\begin{aligned}
(F_m^{\mathrm{can}})^{-1}F_m^{\mathrm{can}}[\bar\psi]&=c^\dagger,\\
(F_m^{\mathrm{can}})^{-1}F_m^{\mathrm{can}}[\psi]
&=B_m^{-1}\big(c-A_{\mathrm{can}}^\dagger(c^\dagger)^T\big).
\end{aligned}
\tag{16}
\]
For one original site/color Majorana column, the squared coefficient
norm of all four rows is at most
\[
2+\frac{20}{(1+m)^2}<23.
\tag{17}
\]
Thus the sum of their four operator squares is bounded by \(23I\).
Adjoint conjugation gives the same estimate for the right-divided
column. The full column norm is unchanged by the unitary output
matrix \(\gamma_0\gamma_i\).

It is essential to differentiate the original source orders directly:
\[
\begin{aligned}
(F_m^{\mathrm{can}})^{-1}D_i^j(cF_m^{\mathrm{can}})
&=\big[(F_m^{\mathrm{can}})^{-1}cF_m^{\mathrm{can}}\big]
\big[(F_m^{\mathrm{can}})^{-1}D_i^jF_m^{\mathrm{can}}\big],\\
(F_m^{\mathrm{can}})^{-1}D_i^j(F_m^{\mathrm{can}}c^\dagger)
&=\big[(F_m^{\mathrm{can}})^{-1}D_i^jF_m^{\mathrm{can}}\big]c^\dagger.
\end{aligned}
\tag{18}
\]
Both complete cubic products occur. Equations (1), (17), (18) bound
each derivative column by \(157\sqrt{23}\), in either divided order.
Restoring \(D_i^j v\) gives \((4\beta_N+157)\sqrt{23}\) for each
of the last two columns in (13). The first source difference has
column norm at most \(2\sqrt{23}\). The entire right side of
(13) consequently has squared column bounded by
\[
\boxed{
\left[9N^3\left(12+\frac{314}{\beta_N}\right)\sqrt{23}\right]^2I
<(1494N^3)^2I .
}
\tag{19}
\]
All \(9N^3\) terms occur before the final triangle estimate; none
of their mixed products is set to zero. To verify the strict constant,
\[
\beta_N>14,\qquad
241^2\cdot23<166^2\cdot49,\qquad 9\cdot166=1494.
\]
The first inequality follows, for example, from
\(e<65/24+1/100<11/4\) and \((11/4)^7<36^2\).

For the complete magnetic source, its coefficient norm squared is
bounded by
\[
\left(2+\frac{20}{(1+m)^2}\right)
\sum_{x,\,i<j,\,c}|F_{ij}^{\,c}(x)|^2<276N^3.
\tag{20}
\]
The complete magnetic spin trace is
\(2\delta_{(i,j),(k,l)}\) on each coherent block, and the original
four-leaf clover gives
\(\sum_c|F_{ij}^{\,c}(x)|^2\le4\).
All spatial/color coefficients occur before applying the full matrix
bounds in (7). These are the same full-source contractions as in
the [integrated magnetic bound](inputs/complete_integrated_electric_row_bound.md).
Since \(276<17^2\), the right side of (14) has column norm less
than \(34N^{3/2}\). For the actual shifted source the bound is
\[
9N^3\left(12+\frac{314}{\beta_N}\right)\sqrt{23}+17N^{3/2}.
\tag{21}
\]
This is an upper estimate of the complete source, with its
electric–magnetic interference retained, not a positive band lower
bound.

## 5. The exact physical form still requiring comparison

The [complete two-arc derivative identity](inputs/complete_integrated_electric_row_bound.md)
is
\[
\begin{aligned}
\frac1{4N^3Z_N}\sum_{k=0}^{t-1}\operatorname{Re}
\sum_a\operatorname{Tr}_{\mathrm{physical}}\Big[
&[T,T_{\Phi_a}]^\dagger T^{2t-3-k}
 [T,T_{\Psi_a}]T^{t-3+k}\\
&+[T,T_{\Phi_a}]^\dagger T^{2t-4-k}
 [T,T_{\Psi_a}]T^{t-2+k}\Big].
\end{aligned}
\tag{22}
\]
Here \(\Phi,\Psi\) are the original real current combinations already
used in that identity. For \((\Phi,\Psi)=(\chi^E,\chi^E)\) this
is \(A\); for \((\Phi,\Psi)=(\chi^E,\chi^B)\) it is \(C\).
Substitution of (13)–(15) retains every intermediate physical
integration, full density, ordered product and equal-momentum state
sector.

The remaining target is a signed lower bound for the sum of both
mixed traces in (22), strictly above minus the two electric squares
with exactly the same powers and normalization. The coefficient
bounds (19)–(21) do not provide that inequality. Their scalar upper
envelope is not the complete electric square; intervening transfer
matrices cannot be commuted through source coefficients. Inverses
of the positive pointwise density do not give inverse convolutions.

The [complete coincident contact](inputs/complete_electric_magnetic_contact.md)
has a separation-independent traced term. Its centered derivative
cancels only after that exact tracing. Neither remaining ordered
commutator in (22) vanishes by this cancellation. No physical
transition-band weight is evaluated here; no unweighted Haar
cancellation is used.

A physical shifted-source band lower bound strong enough to exceed
the magnetic quarter, a positive actual electric row on the
possible-zero set, signed numerator endpoints, determinant margin
and the original small-ratio criterion remain open. The actual
\(N^3Z_Nc_2(t)\), original Pfaffian polynomials, all source/Wilson/
cubic contacts, both arcs and independent histories, Ward and ledger
are unchanged. New completion credit: zero. Reviewed score:
\(1011/25=40.44\).

## Exact checks and provenance

The companion verifier has one primary exact algebra group. It
differentiates a complete six-mode Gaussian density on all 64 Fock
occupations, with non-diagonal \(B_m\), complex pairing and
noncommuting variations. The exterior derivative is computed from
all full minors independently of (9). The two coherent source
orders, all three color labels and all four output positions are
checked, together with the noncommutative kernel identity and the
exact rational constants.

That finite algebra check assigns no physical field, source
coefficient, thermal eigenvalue or history. The all-\(N\) claims
are the analytic estimates above. Every full inherited input is
byte matched to its original path in the fresh PR #238 tree.
The default verifier recomputes the complete author receipt and
compares it exactly with its frozen bytes.

Signed: ChatGPT, GPT-6 Astra Pro, /root/staple_tensor_extension.

