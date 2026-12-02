# Actual complete-current moments on the enlarged negative-mass interval

2 December 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/mass_bracket`.
Original Wilson–Majorana B08.3; continuation of task `cliff40-16`.

This separate note extends the published complete-current energy theorem
to `-3/4 <= m <= -1/4`, including the proposed endpoint `m=-1/2`.
It also supplies a smaller explicit plaquette bound in that same actual
current normalization. All bounds concern the complete original physical
current and the original interacting transfer. They do not establish
the mixed-current Ward sign or change a score. Previously frozen
compact-comparator and review files are unchanged.

The sources are read at immutable commit
`7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`; section 6 lists their
paths and Git blob hashes. Original notation is retained: `T` is the
canonically normalized positive transfer, `T_(chi_a)` its entire
two-step clover-current mark with original output spinor index `a`,
and `K` the product of the original Wilson convolutions. All
Hilbert–Schmidt norms are on the complete physical space, except
explicit fundamental-link outputs measured on the complete kinematic
space as in the source theorem. Throughout,

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
-\frac34\le m\le-\frac14,\quad \beta\ge1.
\tag{1}
\]

## 1. Exact extension of the complete-source supplier

The original canonical density [3, section 2] is

\[
\begin{aligned}
F_m^{\mathrm{can}}
&=e^{-c^TA_{\mathrm{can}}c/2}
  \det B_m\,\Gamma(B_m^{-1})
  e^{-c^{\dagger}A_{\mathrm{can}}^{\dagger}(c^{\dagger})^T/2},\\
B_m&=(1+m)I+W_s,\qquad0\le W_s\le6I,\qquad
\|A_{\mathrm{can}}\|\le3.
\end{aligned}
\tag{2}
\]

There are exactly `6N^3` complex canonical modes. Each pairing factor
and its inverse has norm at most `exp(9N^3)`. Every eigenvalue of the
complete middle factor is a product of unoccupied eigenvalues of
`B_m`. Therefore

\[
\frac14 I\le B_m\le\frac{27}{4}I,
\qquad
4^{-6N^3}I\le\det B_m\,\Gamma(B_m^{-1})
\le(27/4)^{6N^3}I.
\tag{3}
\]

Using `log 4<2` and `log(27/4)<3`, congruence gives

\[
e^{-30N^3}I\le F_m^{\mathrm{can}}\le e^{36N^3}I,
\qquad
\|F_m^{\mathrm{can}}\|,
\|(F_m^{\mathrm{can}})^{-1}\|\le e^{40N^3}.
\tag{4}
\]

The derivative budgets must distinguish a single bond from the original
sum of both incident derivatives. The complete one-bond formula [4,
equation (2)] has coefficient `6/(1+m)`; [5, equation (23)] has
`12/(1+m)` for both incident bonds. Thus the original short-time
numerical budgets remain unchanged:

\[
\begin{aligned}
\|\partial_eF_m^{\mathrm{can}}\|
&\le\frac6{1+m}\|F_m^{\mathrm{can}}\|
\le24e^{40N^3},\\
\|D_i^jF_m^{\mathrm{can}}\|
&\le\frac{12}{1+m}\|F_m^{\mathrm{can}}\|
\le48e^{40N^3}.
\end{aligned}
\tag{5}
\]

These formulas use only the positive matrix (2), its inverse, and the
full number and pairing operators; no smaller mass cap enters their
derivation. The coherent creation and annihilation orders, canonical
hopping-factor cancellation and physical restriction are independent
of the cap. Every inverse transfer product below retains its original
closed-factorization meaning.

The physical test vector in [3] still has squared norm at most
`exp(40N^3)`; its complete adjoint-current test still costs
`2^24 N^6 exp(120N^3)`. The exact filled-state overlap, complete
electric–magnetic Haar cancellation, positive all-link integration
subset and inverse Wilson smoothing estimate have no mass dependence.
Their lower bound is consequently unchanged:

\[
\begin{aligned}
\sum_a\|T_{\chi_a}\|_2^2
&\ge2^{-108}N^{-18}e^{-1520N^3}\beta^{-60N^3}\\
&\ge e^{-2000N^3}\beta^{-64N^3}.
\end{aligned}
\tag{6}
\]

The last step uses `108 log 2+18 log N<=126N^3<480N^3` and
`beta>=1`. The complete upper kernel budgets in [3, section 6]
are still `72N^3 exp(80N^3)` and `2^10 N^3 exp(40N^3)` by
(4)–(5). Retaining all `2^(6N^3)` Fock states and all four rows,

\[
\begin{aligned}
\sum_a\|T_{\chi_a}\|_2^2
&\le4\cdot72^2N^6e^{160N^3}2^{6N^3}
\le e^{200N^3},\\
\sum_a\|T^{-1/2}T_{\chi_a}\|_2^2
&=\sum_a\|T_{\chi_a}T^{-1/2}\|_2^2\\
&\le2^{22}N^6e^{120N^3}2^{6N^3}
\le e^{200N^3},\\
\|T\|_{\mathrm{kin}}&\le e^{40N^3}.
\end{aligned}
\tag{7}
\]

For the first upper bound, `log 2<1`, `log 72<9` and
`log N<=N^3` give total exponent at most
`(2+18+6+160+6)N^3=192N^3`. The inverse-form exponent is at most
`(22+6+120+6)N^3=154N^3`. Both fit the published constants.
The exact source-energy ratio therefore satisfies

\[
\frac{\|T\|_{\mathrm{kin}}
\sum_a\|T^{-1/2}T_{\chi_a}\|_2^2}
{\sum_a\|T_{\chi_a}\|_2^2}
\le e^{2240N^3}\beta^{64N^3}.
\tag{8}
\]

The interpolation [6] uses only positivity, the complete coherent
adjoint and the original two arc lengths. Its coefficient is unchanged:

\[
2\frac{N-4}{2(N/3-2)}\le\frac{16}{5}
\quad\Longleftrightarrow\quad N\ge36.
\tag{9}
\]

Thus the original complete-current identity and energy inequality are

\[
N^3Z_Nc_2(t)=\sum_a
\left\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2,
\tag{10}
\]

\[
\begin{aligned}
&\frac{\displaystyle\sum_a
\left\|\left[-\log\frac T{\|T\|_{\mathrm{kin}}}\right]^{1/2}
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}\\
&\quad+\frac{\displaystyle\sum_a
\left\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\left[-\log\frac T{\|T\|_{\mathrm{kin}}}\right]^{1/2}\right\|_2^2}
{N^3Z_Nc_2(t)}\\
&\qquad\le\frac{16}{5}N^3(2240+64\log\beta).
\end{aligned}
\tag{11}
\]

This actual current-relative bound permits an exponentially small
full current signal. No absolute error is divided by an unspecified
signal.

## 2. Complete normalized half-conjugation at negative mass

The remaining mass dependence of the one-link Haar comparison [4]
is `6 pi/(1+m)`. Its representation estimates and all four
half-conjugation domains are otherwise mass independent. Apply the
same polar unitary to the entire transfer and every entire source as
in [2]. Equations (10)–(11) yield

\[
\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
\left(K^{-1/2}U_eK^{1/2}-U_e\right)
\left[T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\otimes I_2\right]
\right\|_2^2}{2N^3Z_Nc_2(t)}\\
&\quad\le\frac5\beta\left[
\log\frac{54\pi\sqrt e}{25}+\frac{6\pi}{1+m}
+\frac32\log(1+4\beta)
+\frac{16}{15}(2240+64\log\beta)
\right]+\frac4{\beta^2}.
\end{aligned}
\tag{12}
\]

Exactly the same right side bounds each of

\[
K^{1/2}U_eK^{-1/2}-U_e,\qquad
K^{-1/2}U_e^{\dagger}K^{1/2}-U_e^{\dagger},\qquad
K^{1/2}U_e^{\dagger}K^{-1/2}-U_e^{\dagger}.
\tag{13}
\]

The auxiliary full fundamental index supplies exactly the factor two
in (12). The source remains the entire original current; a kinetic
multiplier is not identified with an arbitrary transformed physical
composite. On (1), `6 pi/(1+m)<=24 pi`; at `m=-1/2` it is
exactly `12 pi`.

## 3. A stronger actual current-relative plaquette estimate

A scalar transfer-norm comparison removes the much larger constant
in [1, equation (23)]. In the kinetic-centered presentation, take
the normalized constant gauge function tensored with the fully occupied
canonical state. This is a physical vector. Its complete slice-density
matrix element is exactly one [3, section 3]: the outer pairing
actions on the appropriate bra and ket vanish and the middle
complementary-minor factor equals one. The original constant-mode
Wilson eigenvalue is

\[
\lambda_0(\beta)=\frac{2e^{-\beta}}\beta I_1(\beta)>0.
\tag{14}
\]

The full-vector expectation of `K^(1/2)vF_m^can K^(1/2)` gives

\[
\|T\|_{\mathrm{kin}}
\ge\lambda_0(\beta)^{3N^3}\int v(U)\,dU.
\tag{15}
\]

For a lower bound on this positive integral, include all `3N^3`
original links in their identity-centered Haar balls of radius
`1/(4 sqrt(beta))`. Every complete four-link plaquette has angle
at most `1/sqrt(beta)` and action at most `1/(2 beta)`.
The complete spatial weight is at least `exp(-3N^3/2)` there.
For radius at most one, the normalized SU(2) ball has measure at
least the radius cubed divided by 24. Each chosen link ball thus
has measure at least `1/(1536 beta^(3/2))`. All original spatial
links are retained, giving

\[
\int v(U)\,dU
\ge e^{-3N^3/2}(1536\beta^{3/2})^{-3N^3}.
\tag{16}
\]

Return to the original potential-centered presentation. The complete
density upper bound gives the inherited operator inequality

\[
0<T\le
\lambda_0(\beta)^{3N^3}e^{18N^3}(m+7)^{6N^3}vI.
\tag{17}
\]

Operator monotonicity of the logarithm, with the positive
regularization and form limit of [1], now yields

\[
\begin{aligned}
\beta\sum_{p\,\mathrm{spatial}}
\left(1-\tfrac12\operatorname{tr}U_p\right)
\le{}&-\log\frac{T}{\|T\|_{\mathrm{kin}}}\\
&+N^3\left[
\frac{39}{2}+6\log(m+7)+3\log1536+
\frac92\log\beta\right]I.
\end{aligned}
\tag{18}
\]

Equations (15)–(17) cancel the same original factor
`lambda_0^(3N^3)` exactly. The common polar equivalence preserves
the kinematic norm; no equality of physical and kinematic top
eigenvalues is needed.

Apply (18) to each entire propagated current column in (10).
Spatial translation and cubic covariance of the full four-output
current make the expectation equal for all `3N^3` spatial plaquettes.
Either nonnegative energy term in (11) is bounded by its right side.
The actual normalized result is

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
\left(1-\tfrac12\operatorname{tr}U_p\right)^{1/2}
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2}{N^3Z_Nc_2(t)}\\
&\quad\le
\frac{\frac{14375}{2}+6\log(m+7)+3\log1536+
\frac{2093}{10}\log\beta}{3\beta}.
\end{aligned}}
\tag{19}
\]

The exact sums are `(16/5)2240+39/2=14375/2` and
`(16/5)64+9/2=2093/10`. Independently, the left side is at most two.

There is also an exact full fundamental plaquette bound. The SU(2)
identity `(I_2-U_p)^dagger(I_2-U_p)=
2(1-tr(U_p)/2)I_2` implies

\[
\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
(I_2-U_p)
\left[T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\otimes I_2\right]
\right\|_2^2}{2N^3Z_Nc_2(t)}\\
&\quad\le
\frac{2\left[\frac{14375}{2}+6\log(m+7)+3\log1536+
\frac{2093}{10}\log\beta\right]}{3\beta}.
\end{aligned}
\tag{20}
\]

Both statements refer to the actual potential-centered thermal cut
of (10), not an arbitrary ordered mixed insertion at the position
of the current mark.

## 4. The prescribed running family

At `m=-1/2` and exactly `beta_N=4 log N`, the right side of (12) is

\[
\begin{aligned}
\frac5{4\log N}\left[
\log\frac{54\pi\sqrt e}{25}+12\pi+
\frac32\log(1+16\log N)
+\frac{16}{15}\left(2240+64\log(4\log N)\right)
\right]
+\frac1{4(\log N)^2}
\longrightarrow0.
\end{aligned}
\tag{21}
\]

The right side of (19) is exactly

\[
\frac{\frac{14375}{2}+6\log(13/2)+3\log1536+
\frac{2093}{10}\log(4\log N)}{12\log N}
\longrightarrow0.
\tag{22}
\]

Uniform interval versions replace `12 pi` by `24 pi` and
`log(13/2)` by `log(27/4)`. Their limits are also zero. All
original modes, thermal images, Pfaffian signs and coherent source
terms remain present. Positivity is only used in the complete
transfer norm; a nonnegative pointwise Majorana measure is not assumed.

These constants do not establish finite-prefix smallness. For every
`36<=N<=93`, `4 log N<20`; the right side of (19) is greater than
`7168/60=1792/15>2`. Its universal bound by two is therefore stronger
on that prefix. This is a limitation of the displayed bound, not a
statement about the actual expectation.

## 5. Exact boundary of the new relative estimate

Equations (12)–(13) control one complete fundamental half-conjugation
error applied to the entire propagated original current. Equations
(19)–(20) control a complete original plaquette multiplier applied
to that same current at the stated cut. These are actual normalized
quantities at the proposed negative endpoint, not unweighted
plaquette marginals.

The heavy-spin Ward comparison also introduces the spatial Wilson
and Dirac terms acting on the gluino inside its clover current,
temporal differences of clover coefficients and derivatives of the
complete coherent density with their cubic fermion terms. Those
change the marked source. Neither (10) nor the estimates above
express every changed mark as the multipliers in (12) or (19)
acting on the same current column. A half-conjugated ordered product
is also not bounded by one factor's quadratic form without its
additional domain and product estimate.

The estimates thus pay actual same-current constituents of the
negative-mass comparison. A bound for the complete changed source
is still required to infer the normalized Ward matrix error below
`1/4`, the sign `P_N(-1/2,4 log N)<0` or B08.3.3 completion.
No score file is changed. Uniform constants on all `m>-1` are not
asserted: the original inverse-density and derivative bounds diverge
as `m` decreases to `-1`. The compact interval (1) is the domain
proved with the explicit constants above.

## 6. Immutable sources and distinct review

All files are in
`lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory` at
commit `7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`. Their common
path prefix is `n1/research/cliff40_20261126/15/`.

1. `b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md`,
   blob `6ddfebdf8bf9503cf610cc08bca8af00546bdbca`: original
   canonical density, logarithmic form and physical plaquette cut.
2. `b08_complete_current_energy_20261128/complete_current_transport_limit.md`,
   blob `3df23392760934406eace2455ef9a9f364cc95c5`: complete energy
   and the four original half-conjugation constituents.
3. `b08_complete_current_energy_20261128/integrated/complete_current_short_time_lower_bound.md`,
   blob `4512df67272327851a26cf643faaedea4158a4e0`: physical
   filled-state identity, complete source, Haar support cancellation
   and closed inverse-form bounds.
4. `b08_complete_current_energy_20261128/current/local_haar_current_transport.md`,
   blob `820f674de16035775130b823a60c11758a490cfb`: one-bond
   derivative `6/(1+m)`, all representations and volume cancellation.
5. `b08_complete_current_energy_20261128/current/sources/polynomial_full_current_response.md`,
   blob `30eacc3a0a63b289689f6081e673376358205ea8`: full derivative
   `12/(1+m)` for both incident bonds.
6. `b08_complete_current_energy_20261128/acceptance/complete_unpadded_source_energy.md`,
   blob `47e722dad64937daeee5eb2ed31ab0a076bca24a`: exact
   complete-source interpolation and coefficient `16/5`.

Distinct analytic review is requested for the compact mass extension,
the complete filled-state norm comparison, positive form inequality,
all constants, actual current normalization and source scope.
No numerical evaluation of the interacting period-36 integral,
external human review or formal proof assistant is claimed.
