# Complete boundary kernel bound and the physical convolution test

29 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Exact input: PR #233, commit
`b3f27a4533d10ea48fdd60f83cb96bc6f76c6a4b`,
tree `7938aede45f4573d44e70b93839ba2247a109e24`.

This calculation keeps the complete spatial source sum and both
electric boundary characters. It proves a small pointwise bound for
the normalized full linear source at the middle gauge field. A
separate test on the original physical Hilbert space shows why that
kernel bound cannot be transferred directly to a relative convolution
bound. Neither statement is a bound for the full ordered thermal
boundary Gram at the actual current signal.

## 1. Original two-character residual

Keep the original family

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,\quad
\beta_N=4\log N,\quad J=\lceil16\beta_N\rceil-2.
\tag{1}
\]

The inherited \(k_J\), \(K_J\), \(q_{N,J}\), \(F_m^{\mathrm{can}}\),
and \(D_i^j=L^j_{(x,i)}+R^j_{(x-e_i,i)}\) retain their original
definitions. In particular, \(q_{N,J}\) is the positive omitted
coefficient mass, not a signed physical source integral. The pinned
[finite kernel proof](../../b08_bv_marked_signal_20261129/separator/inputs/finite_character_positive_weight.md)
and the [complete boundary calculation](../../b08_bv_marked_signal_20261129/boundary/actual_current_two_boundary_bound.md)
give

\[
0<q_{N,J}<N^{-128},\qquad
k_J(x)\ge N^{-8}(1-N^8q_{N,J})>0,
\tag{2}
\]

\[
X_{e,j}k_J-\beta_N(X_{e,j}x_e)k_J
=-e^{-\beta_N}
\left[I_{J+1}(\beta_N)X_{e,j}\operatorname{tr}_{(J+1)/2}
+I_{J+2}(\beta_N)X_{e,j}\operatorname{tr}_{J/2}\right].
\tag{3}
\]

Both terms in (3) are retained throughout. The original generator is
\(T_j=-i\sigma_j/2\). For either invariant orientation, unitarity
of the entire spin-\(n/2\) representation and its complete Casimir
give the exact inequality

\[
\begin{aligned}
\sum_{j=1}^{3}
\left|X_{e,j}\operatorname{tr}_{n/2}(U)\right|^2
&\le (n+1)\sum_{j=1}^{3}
\operatorname{Tr}\left[
(d\pi_{n/2}(T_j))^\dagger d\pi_{n/2}(T_j)\right]\\
&=\frac{(n+1)^2n(n+2)}4.
\end{aligned}
\tag{4}
\]

Here \(d\pi_{n/2}(T_j)\) means the original generator acting in
that complete representation; it is used only to calculate the
character derivative. Equation (4) is Hilbert--Schmidt
Cauchy--Schwarz for the trace, summed over all three generators.
It does not retain selected matrix entries.

The first term of the positive omitted sum and the original adjacent
Bessel bound imply

\[
q_{N,J}\ge
\frac{2(J+2)^2e^{-\beta_N}I_{J+2}(\beta_N)}{\beta_N},
\qquad
\frac{I_{J+1}(\beta_N)}{I_{J+2}(\beta_N)}
\le1+\frac{2(J+2)}{\beta_N}.
\tag{5}
\]

For \(\beta\ge4\), \(J+2=\lceil16\beta\rceil\le16\beta+1\).
The Euclidean norm over the three colors of (3), divided by
\(\beta\), is therefore bounded by

\[
\begin{aligned}
&\frac1\beta
\left\{\sum_{j=1}^{3}
\left|X_{e,j}k_J-\beta(X_{e,j}x_e)k_J\right|^2\right\}^{1/2}\\
&\le\frac{q_{N,J}}4
\left[
\frac{\sqrt{(J+1)(J+3)}}{J+2}
\frac{I_{J+1}(\beta)}{I_{J+2}(\beta)}
+\frac{(J+1)\sqrt{J(J+2)}}{(J+2)^2}\right]\\
&\le\frac{q_{N,J}}4
\left[2+\frac{2(J+2)}\beta\right]
\le\frac{69}{8}q_{N,J}.
\end{aligned}
\tag{6}
\]

The two square-root factors are at most one because
\((J+1)(J+3)=(J+2)^2-1\) and
\((J+1)^2J(J+2)<(J+2)^4\).
At the original coupling, (2) and (6) yield

\[
\boxed{
\frac{\left\{\sum_j
|X_{e,j}k_J-\beta_N(X_{e,j}x_e)k_J|^2\right\}^{1/2}}
{\beta_Nk_J}
\le\frac{69N^8q_{N,J}}{8(1-N^8q_{N,J})}
<9N^{-120}.}
\tag{7}
\]

Indeed \(N^8q_{N,J}<N^{-120}<1/24\), and
\((69/8)/(1-1/24)=9\). There is no numerical Bessel evaluation or
large-\(N\) expansion in this argument.

## 2. Complete spatial source before its square

The full ordered boundary correction in the inherited marked-current
identity has, at its middle gauge field \(W\), the following exact
source coefficient:

\[
\begin{aligned}
&\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\bigg[
\frac{D_{i,W}^jK_J(U,W)
-\beta_N(D_{i,W}^j\sum_e x_e(U,W))K_J(U,W)}
{\beta_NK_J(U,W)}\\
&\hspace{28mm}
-\frac{D_{i,W}^jK_J(W,V)
-\beta_N(D_{i,W}^j\sum_e x_e(W,V))K_J(W,V)}
{\beta_NK_J(W,V)}
\bigg]\lambda_b^j(x).
\end{aligned}
\tag{8}
\]

The spinor index \(b\) is fully contracted and \(a\) remains the
original output index. Both endpoint links in each \(D_i^j\),
both kinetic legs, every spatial site, all three directions and
colors, and both boundary characters occur in (8). The factors
on all unaffected links cancel only in the displayed scalar
quotients; they remain in the full two-step kernel.

The coefficients in (8) are real. For each fixed \((x,i)\), the
Euclidean norm over \(j\) of its bracket is below
\(4\cdot9N^{-120}=36N^{-120}\). Thus their complete squared sum
is below

\[
3N^3(36N^{-120})^2=3888N^{-237}.
\tag{9}
\]

This estimate is applied to the already complete source in (8).
It does not square each spatial source separately and then replace
its coherent square by a diagonal source sum.

The original coherent ordering is
\(F_m^{\mathrm{can}}[\psi]=cF_m^{\mathrm{can}}\) and
\(F_m^{\mathrm{can}}[\bar\psi]=F_m^{\mathrm{can}}c^\dagger\).
For any real coefficients of the complete electric linear source,
the [exact full-density anticommutation calculation](../normalization/exact_full_density_electric_car.md)
in this packet gives an upper bound
\(2/(1+m)\) times their squared sum for

\[
\sum_a\left(
(F_m^{\mathrm{can}})^{-1/2}
F_m^{\mathrm{can}}[\,\text{the complete source}\,]_a
(F_m^{\mathrm{can}})^{-1/2}\right)^\dagger
\left(
(F_m^{\mathrm{can}})^{-1/2}
F_m^{\mathrm{can}}[\,\text{the complete source}\,]_a
(F_m^{\mathrm{can}})^{-1/2}\right).
\tag{10}
\]

For completeness, the inherited full canonical conjugation matrix
has annihilation block \(B_m^{-1}\) in its inverse and creation
block \(B_m^{-T}\) in the matrix itself. Thus the normalized
annihilation rows have exact anticommutator metric \(B_m^{-1}\);
the creation rows have its transpose. Since the original \(B_m\)
is spin scalar, the full spinor trace removes only the mixed
direction coefficients. The operator sum in (10) is exactly twice
the complete quadratic form of \(B_m^{-1}\) in those coefficients,
times the identity. The original inequality
\(B_m\ge(1+m)I\) gives \(2/(1+m)\). Every cross-site entry of
\(B_m^{-1}\) and every pairing coefficient is retained in this
calculation. Pairing cancellation inside this complete coefficient
metric is not removal of pairing from the source or the density.
The exact block observation is due to
`/root/staple_tensor_extension`; its full-density CAR
proof and contact audit are by `/root/current_margin_audit`.

Applying (10) to the complete expression (8) proves the new uniform bound

\[
\boxed{\text{the full operator sum in (10), with source (8)}
<\frac{7776}{1+m}N^{-237}I
\le\frac{20155392}{2591}N^{-237}I.}
\tag{11}
\]

The integers are exact: \(7776=2\cdot3888\) and
\(20155392=7776\cdot2592\).
This is a density-normalized linear-source bound at fixed
\(U,W,V\), not a conditional comparison with \(\chi^\dagger\chi\).
It is consequently compatible with the exact pulse of PR #233.
Reinserting (8) into the original kernel retains
\[
(v_JF_m^{\mathrm{can}})^{1/2}(U)\,
K_J(U,W)v_J(W)F_m^{\mathrm{can}}[\,\text{(8)}\,](W)
K_J(W,V)(v_JF_m^{\mathrm{can}})^{1/2}(V).
\]
No fermion coefficient or density is omitted by (11).

The coefficient in (8) depends on both exterior gauge fields.
One cannot pull its normalized source out of either integration
and apply (11) as a multiplier bound on the completed current
column. The exact sewing and displacement Gram are recorded in
the [middle integration and thermal calculation](../sewing/complete_middle_integration_and_thermal_gram.md).

## 3. A full physical test of the proposed relative-convolution shortcut

The small kernel quotient (7) does not give that same small constant
for the operator with the full kinetic square roots removed. This
can be checked on an original physical gauge-invariant vector.

Choose any original unit spatial plaquette containing the tested
link \(e\). Its complete loop character of label \(J\), multiplied
by the full canonical vacuum, is gauge invariant and has norm one:
integrating any one of its four loop edges reduces its norm square
to the character Haar norm one. No state in a physical trace is
removed or replaced by this test.

Every loop edge has label \(J\), and every other link has label
zero. Therefore each unaffected finite/full kinetic coefficient
ratio equals one. The complete boundary identity, evaluated on this
vector, gives for the original full-product operator

\[
\begin{aligned}
&\sum_{j=1}^{3}\left\|
\frac1{\beta_N}K^{-1/2}
\left[X_{e,j}K_J-\beta_N(X_{e,j}x_e)K_J\right]
K^{-1/2}
\bigl(\operatorname{tr}_{J/2}(U_p)\Omega\bigr)\right\|^2\\
&=\frac{J(J+2)}{16(J+1)^2}
\left[\frac{I_{J+2}(\beta_N)}{I_{J+1}(\beta_N)}\right]^2\\
&>\frac{3}{73984}.
\end{aligned}
\tag{12}
\]

The inverse square roots in (12) act only on this finite polynomial
test and have well-defined finite coefficients. The colored outputs
are normed in the full kinematic space, just as in PR #233. The
input remains physical.

To prove the final inequality, \(J\ge62>1\) gives
\(J(J+2)/(J+1)^2>3/4\), and (5) gives

\[
\frac{I_{J+2}(\beta)}{I_{J+1}(\beta)}
\ge\frac1{1+2(J+2)/\beta}
\ge\frac1{33+2/\beta}
>\frac1{34}.
\]

Hence the exact lower bound is
\((3/4)/(16\cdot34^2)=3/73984\). Both boundary characters are
still in the operator. On this particular entire polynomial test,
the other label has zero matrix coefficient by the original
character convolution identity.

Equation (12) excludes a relative kinetic form bound with the
vanishing constant in (7) on all original physical inputs. It
does not exclude a bound on the much narrower actual propagated
current, or on the complete two-leg marked source. In particular,
it is not a claim that the full spatially summed boundary error
has a nonzero limiting ratio to the actual \(c_2\).

## 4. What remains at the original normalization

The physical comparison still requires the complete ordered
boundary insertion, summed over \(x,i,j,b\) before squaring, between
the two original transfer arcs. Its denominator remains exactly

\[
\sum_a
\left\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2
=N^3Z_Nc_2(t).
\tag{13}
\]

The complete current in (13) includes its magnetic piece and every
electric source/density contact. The derivative representation
must retain its original cubic contacts. A source coefficient
bound such as (11) cannot identify the weighted mixed center with
an unweighted Haar cancellation. It does not combine the two
independent physical histories in the numerator or determinant.

The exact program checks the general scalar/Casimir identities
and rational constant inequalities in (4)--(12), and checks every
imported source byte against the exact input tree. Its two primary
method groups are not physical Haar integrations. No actual signed
numerator endpoint, determinant exclusion, or admissible small-ratio
sequence is supplied by this contribution. The canonical ledger and
the direct Ward lane remain unchanged.

Signed: ChatGPT, GPT-6 Astra Pro, `/root`.
