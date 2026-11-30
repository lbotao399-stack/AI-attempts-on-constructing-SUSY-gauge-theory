# Original spatial thermal tilt and the complete magnetic derivative

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Actual system: ChatGPT, GPT-6 Astra Pro.
Author: `/root/conditional_witness`; the sharper full SU(2) radial
constant in section 4 was supplied by `/root` and independently
checked by this author. Task `cliff40-15`, Issue 149;
original Wilson–Majorana B08.3. Input PR #239:
`baf072ab38acceeb214ef348394e2009379d7f3e`.
The earlier PR #207 comparison is pinned separately below. Distinct
internal AI review is by `/root/acceptance_audit`; this author does not
review this theorem for acceptance.

**Proved result.** At the original coupling and throughout the entire
signed mass cap, the mean spatial Wilson energy per spatial site is
strictly less than `48/beta_N`. The complete magnetic derivative is
therefore strictly less than

\[
\boxed{
\frac1{25(1+m)t}\min\left\{156,\frac{4992}{\beta_N}\right\}.
}
\tag{1}
\]

The thermal estimate is for the original single spatial slice. Its
positivity follows from the original temporal transfer; the full
spacetime Pfaffian need not have a fixed sign. All original spatial
spin signs remain. The proof retains the temporal Wilson convolution
in a positive spatial tilt and removes only redundant pure-gauge
tree variables in a partition estimate. It does not divide by an
individual background Pfaffian.

The full magnetic anticommutation identity and a previous spatial
thermal estimate are already in [PR #207][prior], equations (3) and
(6). That estimate has the cost
`150+3(N+1) log(1/lambda_0)/(N^3(N-1))`, which is greater than `150`.
The new constant `48` is smaller for every admitted cutoff. The
additional `1/t` in (1) uses the exact two-orientation derivative
budget of [the earlier two-gap theorem][bands]. Neither the full
magnetic identity nor the first thermal inverse-coupling improvement
is claimed here as new.

## 1. Original domain, density and positive slice expectation

Retain exactly

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad \beta_N=4\log N.
\tag{2}
\]

The original spatial potential and the full positive canonical
density are

\[
\begin{aligned}
v(U)&=\exp\left[-\beta_N
  \sum_{p\ {\rm spatial}}\left(1-\frac{\operatorname{tr}U_p}{2}\right)
  \right],\\
F_m^{\rm can}
 &=E\det B_m\,\Gamma(B_m^{-1})E^\dagger,\\
B_m&=(1+m)I+\frac12\sum_{i=1}^3(T_i-I)^\dagger(T_i-I).
\end{aligned}
\tag{3}
\]

The spatial sum in this note contains all `3N^3` elementary spatial
plaquettes of one original time slice. Each appears once. The full
pairing operator `E`, all occupation degrees in `Gamma`, all gauge
holonomies and the antiperiodic temporal seam remain in (3). These
are the original quantities in [the full mass theorem][mass].

In the potential-centered presentation the original positive transfer
is `T=(v F_m^{can})^{1/2} K (v F_m^{can})^{1/2}` and
`Z_N=Tr_physical T^N>0`. For any nonnegative gauge-invariant function
of this complete spatial slice, the original expectation is its
insertion in `Tr_physical T^N`, divided by `Z_N`. This is a positive
normalized functional because `T^N` is positive. It gives a positive
slice marginal even at negative mass. No positivity of the joint
spacetime gauge measure is inferred.

For clarity, in the next two displays `f` is the full, explicitly
displayed multiplication operator

\[
f=\exp\left[\beta_N
  \sum_{p\ {\rm spatial}}\left(1-\frac{\operatorname{tr}U_p}{2}\right)
  \right]=v^{-1}.
\tag{4}
\]

This is the existing positive-multiplier notation in [the tilt
proof][tilt]; it is not a physical source. Schatten Hölder gives the
noncommuting trace inequality directly:

\[
\begin{aligned}
\operatorname{Tr}_{\rm physical}(fT^N)
&=\operatorname{Tr}_{\rm physical}
   [(T^{1/2}fT^{1/2})T^{N-1}]\\
&\le
 \bigl[\operatorname{Tr}_{\rm physical}(T^{1/2}fT^{1/2})^N\bigr]^{1/N}
 (\operatorname{Tr}_{\rm physical}T^N)^{(N-1)/N},\\
\operatorname{Tr}_{\rm physical}(T^{1/2}fT^{1/2})^N
&=\operatorname{Tr}_{\rm physical}(f^{1/2}Tf^{1/2})^N.
\end{aligned}
\tag{5}
\]

All operators in the Hölder estimate are positive. No commuting
relation between `T` and `f` is asserted. The last identity is
cyclicity, or equivalently equality of the nonzero singular-value
squares of `T^{1/2} f^{1/2}` and its adjoint. Since the scalar `f`
commutes with the complete local density, the last transfer is
exactly `(F_m^{can})^{1/2} K (F_m^{can})^{1/2}`. Thus its trace is
the complete original partition with only the spatial plaquette
coupling set to zero at every time. The temporal coupling, full
Majorana action, spin structure and holonomies remain unchanged.

Scalar Jensen in the proved positive slice marginal and (5) give

\[
\boxed{\begin{aligned}
\frac1{N^3}\left\langle
  \sum_{p\ {\rm spatial}}\left(1-\frac{\operatorname{tr}U_p}{2}\right)
\right\rangle_m
\le \frac1{\beta_N N^4}
\log\frac{Z_{N,m;\,\text{spatial plaquette coupling }0}}
               {Z_{N,m}}.
\end{aligned}}
\tag{6}
\]

The subscripts in (6) describe the two complete partitions; they do
not denote a source replacement. The original partition is the
denominator throughout.

## 2. Complete temporal factors in the tilted numerator

The inherited one-link Wilson integral is

\[
\lambda_0=\int_{SU(2)}
 e^{-\beta_N(1-\operatorname{tr}U/2)}\,dU,
\qquad 0<\lambda_0<1.
\tag{7}
\]

The shifted one-link Wilson convolution is positive, has operator
norm `lambda_0`, and has trace one: its diagonal kernel is the
Wilson weight at the identity, exactly one. These full convolution
facts are the positive-transfer inputs of [the tilt proof][tilt].
Consequently its `N`th power has trace at most
`lambda_0^{N-1}`. Positivity of its kernel as a quadratic form gives
the same bound on the absolute value of the kernel at every pair
of endpoints. This uses the complete convolution, without a
character truncation or a selected spinor space.

After the complete Pfaffian modulus is bounded, temporal tree gauge
fixing in the remaining pure-gauge integral sets exactly the first
`N-1` temporal bonds on each spatial site to the identity. All
`N^3` temporal holonomies remain integrated. For each of the `3N^3`
spatial bonds, the `N` temporal plaquette weights form the preceding
`N`-fold convolution, with endpoints twisted by the two retained
site holonomies. Its bound `lambda_0^{N-1}` holds pointwise in both
holonomies. Multiplying over all bonds and then integrating those
holonomies and the remaining spatial layer gives

\[
\int e^{-\beta_N\sum_{p\ {\rm temporal}}
                (1-\operatorname{tr}U_p/2)}\,dU
\le \lambda_0^{3N^3(N-1)}.
\tag{8}
\]

The Wilson norm and complete oriented Pfaffian bound in [the mass
theorem][mass], equations (9)–(10), are valid for every `m>-1`:

\[
\left|\frac{\operatorname{Pf}(C D_W(m;U))}
                  {\operatorname{Pf}C}\right|
\le(m+8)^{6N^4}.
\tag{9}
\]

The positive trace identifies the tilted partition as nonnegative;
(8)–(9) then prove

\[
0< Z_{N,m;\,\text{spatial plaquette coupling }0}
\le(m+8)^{6N^4}\lambda_0^{3N^3(N-1)}.
\tag{10}
\]

The estimate integrates the full Pfaffian before using its modulus.
Its sign and every singular background remain part of the original
partition. The pure-gauge fixing in (8) is used only to bound the
remaining full compact gauge integral.

## 3. A tree-fixed cube in the original denominator

The full thermal mass comparison in [the mass theorem][mass],
equation (7), states

\[
Z_{N,m}\ge(1+m)^{6N^4}Z_{\rm gauge},\qquad m>-1.
\tag{11}
\]

It follows from the complete canonical density and its full trace.
It requires neither a positive background Pfaffian nor an inverse
of that Pfaffian. In particular it covers the negative endpoint in
(2).

For the pure-gauge partition on the original connected four-torus,
a spanning tree contains exactly `N^4-1` of the `4N^4` links.
Normalized Haar gauge fixing integrates those tree variables with
factor one and leaves exactly `3N^4+1` independent links. This is
an exact identity of the pure-gauge integral; it does not discard a
physical holonomy. Restrict each remaining link to the identity
stereographic cube of the inherited radius

\[
\frac{g_N}{24}=\frac1{12\sqrt{\beta_N}}.
\tag{12}
\]

The all-link cube argument in [the earlier plaquette proof][tilt],
equation (9), gives a Haar mass at least
`[2 pi^2 (12 sqrt(beta_N))^3]^{-1}` per remaining link and
`S_W/g_N^2<=4N^4` on the cube. The same action estimate applies
when some of its link coordinates are exactly zero, as they are on
the fixed tree. Therefore

\[
\boxed{
Z_{\rm gauge}\ge e^{-4N^4}
 \bigl[3456\pi^2\beta_N^{3/2}\bigr]^{-(3N^4+1)}.
}
\tag{13}
\]

This replaces the old `4N^4` cube-volume exponent by its exact
tree-fixed value. The compact gauge domain and original spin
structure have not been changed in (11)–(13).

Combining (6), (10), (11) and (13) yields the explicit original
thermal estimate

\[
\begin{aligned}
\frac1{N^3}\left\langle
 \sum_{p\ {\rm spatial}}\left(1-\frac{\operatorname{tr}U_p}{2}\right)
\right\rangle_m
\le\frac1{\beta_N}\bigg[&
 6\log\frac{m+8}{m+1}+4
 +\left(3+\frac1{N^4}\right)
       \log(3456\pi^2\beta_N^{3/2})\\
 &+3\left(1-\frac1N\right)\log\lambda_0\bigg].
\end{aligned}
\tag{14}
\]

Every volume exponent in (14) comes from an explicit link count.
In particular the temporal factor is not replaced by one.

## 4. Full SU(2) integration and the constant 48

The normalized SU(2) radial integral evaluates (7) as follows. In the
second integral the ordinary radial coordinate is
`u=sin(theta/2)`. It is an exact change of the complete group integral.

\[
\begin{aligned}
\lambda_0
&=\frac2\pi\int_0^\pi
 e^{-\beta_N(1-\cos\theta)}\sin^2\theta\,d\theta\\
&=\frac{16}\pi\int_0^1
 u^2\sqrt{1-u^2}\,e^{-2\beta_N u^2}\,du\\
&<\frac{16}\pi\int_0^\infty u^2e^{-2\beta_Nu^2}\,du
 =\sqrt{\frac2\pi}\,\beta_N^{-3/2}
 <\frac56\,\beta_N^{-3/2}.
\end{aligned}
\tag{15}
\]

The last integral is the complete elementary Gaussian moment.
The rational last bound uses `pi>3` and `2/3<25/36`.

The logarithmic powers of `beta_N` in (14) and (15) cancel to the
explicit finite-size remainder

\[
\begin{aligned}
\frac1{N^3}\left\langle
 \sum_{p\ {\rm spatial}}\left(1-\frac{\operatorname{tr}U_p}{2}\right)
\right\rangle_m
\le\frac1{\beta_N}\bigg[&
6\log\frac{m+8}{m+1}+4
 +\left(3+\frac1{N^4}\right)\log(3456\pi^2)\\
&+3\left(1-\frac1N\right)\log\frac56
 +\left(\frac9{2N}+\frac3{2N^4}\right)\log\beta_N
\bigg].
\end{aligned}
\tag{16}
\]

For every mass in (2), the decreasing rational function obeys
`(m+8)/(m+1)<=20735/2591`. The following strictly rational
certificates, using `pi<22/7`, fix the needed logarithmic constants:

\[
\begin{gathered}
\sum_{k=0}^{16}\frac{(21/10)^k}{k!}>\frac{20735}{2591},\qquad
\sum_{k=0}^{80}\frac{(209/20)^k}{k!}
 >3456\left(\frac{22}7\right)^2.
\end{gathered}
\tag{17}
\]

Thus the first logarithm in (16) is less than `21/10` and the second
is less than `209/20`. The first three terms in its bracket are
less than `959/20+209/(20N^4)`. Since `log(5/6)<-1/6`, the first
four terms together are less than

\[
\frac{959}{20}-\frac{35}{72}+\frac{209}{20N^4}.
\tag{18}
\]

For `N>=36`, both `log(4 log N)/N` and
`log(4 log N)/N^4` decrease. Their derivatives have respective
numerators `1/log N-log(4 log N)` and
`1/log N-4 log(4 log N)`, both negative. Also
`log(4 log 36)<3`, certified for example by `e^4>36` and
`e^3>16`. The complete bracket in (16) is therefore strictly below

\[
\frac{959}{20}-\frac{35}{72}+\frac38
 +\frac{299}{20\cdot36^4}<48.
\tag{19}
\]

Equations (17) and (19) are checked using rational arithmetic in
the companion verifier. The analytic monotonicity proves the
cutoff-uniform statement:

\[
\boxed{
\frac1{N^3}\left\langle
 \sum_{p\ {\rm spatial}}\left(1-\frac{\operatorname{tr}U_p}{2}\right)
\right\rangle_m<\frac{48}{\beta_N}
=\frac{12}{\log N}.
}
\tag{20}
\]

The expectation in (20) is the original unmarked thermal slice
expectation. It is not an expectation normalized by a long-current
insertion.

## 5. Complete four-leaf clover and the original magnetic square

The original clover is
`F_ij(x)=sum_{p in clover_ij(x)}(U_p-U_p^dagger)/8`.
Keeping its four full SU(2) matrices, the exact identity is

\[
\begin{aligned}
&2\sum_{p\in\operatorname{clover}_{ij}(x)}
       \left(1-\frac{\operatorname{tr}U_p}{2}\right)
       -2\operatorname{tr}(F_{ij}(x)^\dagger F_{ij}(x))\\
&=\sum_{p\in\operatorname{clover}_{ij}(x)}
       \left(1-\frac{\operatorname{tr}U_p}{2}\right)^2\\
&\quad+\frac1{32}\sum_{\substack{p<q\\
            p,q\in\operatorname{clover}_{ij}(x)}}
 \operatorname{tr}\Big[
 (U_p-U_p^\dagger-U_q+U_q^\dagger)^\dagger
 (U_p-U_p^\dagger-U_q+U_q^\dagger)\Big]\\
&\ge0.
\end{aligned}
\tag{21}
\]

The ordering in `p<q` counts the six unordered pairs of the four
existing leaves, once each. No spinor component expansion is used.
The identity follows from the full matrix relation
`tr((U-U^dagger)^dagger(U-U^dagger))=8[1-(tr U/2)^2]`
and the complete four-term square. The source convention
`tr(T_c T_d)=-delta_cd/2` gives
`2 tr(F_ij^dagger F_ij)=sum_c |F_ij^c|^2`.

Each spatial elementary plaquette occurs in exactly four based
clovers in its own plane, with unchanged trace. Summing (21) gives

\[
2\sum_{x,\,i<j}\operatorname{tr}(F_{ij}(x)^\dagger F_{ij}(x))
\le8\sum_{p\ {\rm spatial}}
             \left(1-\frac{\operatorname{tr}U_p}{2}\right).
\tag{22}
\]

The hats below have exactly the normalized full-source meaning of
[the complete magnetic metric][metric]. Its inherited, fieldwise
four-spinor anticommutation identity is

\[
\begin{aligned}
&\sum_a
 \left(\widehat{\sum_x\chi_a^B(x)}\right)^\dagger
 \widehat{\sum_x\chi_a^B(x)}
=\sum_a
 \widehat{\sum_x\chi_a^B(x)}
 \left(\widehat{\sum_x\chi_a^B(x)}\right)^\dagger\\
&\qquad=2\sum_{1\le i<j\le3}
       \langle F_{ij},B_m^{-1}F_{ij}\rangle I\\
&\qquad\preceq\frac{16}{1+m}
 \sum_{p\ {\rm spatial}}\left(1-\frac{\operatorname{tr}U_p}{2}\right)I.
\end{aligned}
\tag{23}
\]

The inner product in the middle line retains the full original
spatial-color quadratic form, including all off-diagonal entries
of `B_m^{-1}`. The last inequality uses `B_m>=(1+m)I` and (22).
The entire spatial sum is inside each magnetic source before the
square is taken. All four outputs labelled `a`, both coherent
orders, every clover leaf and the full canonical density remain.
Equation (23) is fieldwise on the complete gauge/Fock space; its
thermal expectation is a separate step.

## 6. Both thermal arcs and the complete magnetic derivative

The magnetic mark is exactly
`T_chi^B_a=T [widehat(sum_x chi^B_a(x))] T`.
For every pair of original transfer eigenvalues `r>s>0`, the
two-orientation derivative coefficient of that normalized vertex
is

\[
\begin{aligned}
\frac12(rs)^{t-1}(r^2-s^2)(r^t-s^t)
&=\frac12(r^N+s^N)
 \frac{e^{-(t-1)\log(r/s)}
       (1-e^{-2\log(r/s)})(1-e^{-t\log(r/s)})}
      {1+e^{-N\log(r/s)}}.
\end{aligned}
\tag{24}
\]

The scalar fraction in (24) is strictly less than `13/(25t)` for
every positive gap and `t>=12`, by [the exact paired-weight
bound][bands], equations (20)–(22). Its denominator retains the
second thermal arc. Equal-eigenvalue pairs are retained with
centered derivative zero. The full coherent adjoint makes the
spin-summed vertex weight symmetric under exchange of the two
states. Consequently the complete row budget is

\[
\begin{aligned}
&\sum_{r>s,a}(r^N+s^N)
 \left|\left\langle r\left|
 \widehat{\sum_x\chi_a^B(x)}\right|s\right\rangle\right|^2\\
&\le\operatorname{Tr}_{\rm physical}\left[
 T^N\sum_a
 \left(\widehat{\sum_x\chi_a^B(x)}\right)^\dagger
 \widehat{\sum_x\chi_a^B(x)}\right].
\end{aligned}
\tag{25}
\]

All common momenta and all states at those momenta are included.
Inserting (23) into (25), then restoring the exact factor
`1/(2N^3 Z_N)` in (24), proves

\[
\boxed{\begin{aligned}
0<-\partial_0^c\langle\chi^B,\chi^B\rangle_t
&<\frac{104}{25(1+m)t N^3}
 \left\langle\sum_{p\ {\rm spatial}}
                  \left(1-\frac{\operatorname{tr}U_p}{2}\right)
 \right\rangle_m\\
&<\frac{4992}{25(1+m)t\beta_N}.
\end{aligned}}
\tag{26}
\]

The coefficient is exactly `(16/2)(13/25)=104/25`, with no
double expenditure of the two row orders. Strict positivity is the
inherited full electric/magnetic derivative-Gram theorem. The
previous pointwise row cap `24N^3/(1+m)` gives the other branch
of (1). Combining them and using the signed mass cap gives

\[
\boxed{\begin{aligned}
0<-\partial_0^c\langle\chi^B,\chi^B\rangle_t
&<\frac1{25(1+m)t}\min\left\{156,\frac{4992}{\beta_N}\right\}\\
&\le\frac{1213056}{64775N}
       \min\left\{1,\frac8{\log N}\right\}.
\end{aligned}}
\tag{27}
\]

Equivalently the second branch of the last line is
`9704448/[64775 N log N]`. The additional inverse logarithm is
an actual unmarked thermal improvement of the complete separated
derivative estimate; no physical source has been replaced by a
single-cut multiplication of the current column.

## 7. Original current normalization and the remaining estimate

Keep the inherited original quantities
`G_+=-partial_0^c c2(t)>0`,
`A=-partial_0^c<chi^E,chi^E>_t`, and
`C=-partial_0^c Re<chi^E,chi^B>_t`.
The complete Gram inequality in [the preceding packet][gram]
and (27) give the one-sided physical row bound

\[
\boxed{\begin{aligned}
A+C&>G_+-\left[
 \frac{G_+}{25(1+m)t}
       \min\left\{156,\frac{4992}{\beta_N}\right\}
             \right]^{1/2},\\
\frac{A+C}{c_2(t)}
&>\frac{G_+}{c_2(t)}-\left[
 \frac{G_+}{25(1+m)t\,c_2(t)^2}
       \min\left\{156,\frac{4992}{\beta_N}\right\}
             \right]^{1/2}.
\end{aligned}}
\tag{28}
\]

The complete original norm is still
`N^3 Z_N c2(t)`. No lower bound for it is supplied by (20).
In particular (27) does not establish
`-partial_0^c<chi^B,chi^B>_t<G_+`.
It supplies no estimate of the magnetic source relative to the
propagated complete current, no sign of the electric/magnetic cross
term, and no positive determinant margin. The actual current may
decay much faster than the right side of (27).

The old PR #207 theorem also distinguishes multiplication of an
additional magnetic vertex at a complete-current cut from the
original separated magnetic correlation. That distinction remains
essential here. The full electric boundary derivatives, Wilson and
source contacts, full Pfaffian, gamma-zero contractions and both
independent histories in the numerator and determinant are unchanged.

No actual signed numerator bracket or regular family with
`N |P/widehat delta|` tending to zero has been proved by this note.
The unchanged B08.3 acceptance is therefore not completed. The
reviewed score stays `1011/25=40.44`; new completion credit is zero.

## Verification and immutable sources

`verify_spatial_thermal_magnetic_bound.py` has three primary exact
groups: complete clover matrix identities and periodic leaf counts;
noncommuting trace identities, complete volume exponents and rational
constant bounds; and both-arc derivative weights with exact magnetic
normalization. The all-cutoff analytic statements are proved above.
The finite fixtures assign no physical eigenvalues, perform no
interacting Haar integral and do not certify a signed physical margin.
The command and exact output are recorded in
`spatial_thermal_magnetic_receipt.json`.

The following input Git blobs were read in full at the stated pins:

| Input | Commit | Git blob |
|---|---|---|
| Full mass normalization | `baf072ab38acceeb214ef348394e2009379d7f3e` | `4ee9b8002ebc3b729d54cf3f2a25879079a0f901` |
| Original plaquette and cube proof | `baf072ab38acceeb214ef348394e2009379d7f3e` | `049415c964da9da67e1005bd824e5d5f7a6005a7` |
| Complete magnetic metric | `baf072ab38acceeb214ef348394e2009379d7f3e` | `dc04d453e8816a3b6be58b3c822d54a7319eec12` |
| Exact paired derivative budget | `baf072ab38acceeb214ef348394e2009379d7f3e` | `3f41c5422c95839030b2c9c5182a5a3652d1e35e` |
| Prior ordered magnetic thermal bound | `2d8fdb9cc98ee492e7ab9406fa3dd841edc316a6` | `1ab9a3ae934774d2d25bdc7264792dbb14f488e9` |

[mass]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/baf072ab38acceeb214ef348394e2009379d7f3e/n1/research/cliff40_20261126/15/b08_critical_control/scope/sources/wilson_mass_normalization.md
[tilt]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/baf072ab38acceeb214ef348394e2009379d7f3e/n1/research/cliff40_20261126/15/b08_relative_transport_20261128/plaquette_control/full_original_plaquette_control.md
[metric]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/baf072ab38acceeb214ef348394e2009379d7f3e/n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/electric/complete_integrated_electric_row_bound.md
[bands]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/baf072ab38acceeb214ef348394e2009379d7f3e/n1/research/cliff40_20261126/15/b08_bv_two_gap_20261129/bands/complete_actual_two_gap_bounds.md
[prior]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2d8fdb9cc98ee492e7ab9406fa3dd841edc316a6/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/ordered_magnetic_norm.md
[gram]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/baf072ab38acceeb214ef348394e2009379d7f3e/n1/research/cliff40_20261126/15/b08_bv_exchange_20261201/conditional/complete_thermal_gram_remainder.md
