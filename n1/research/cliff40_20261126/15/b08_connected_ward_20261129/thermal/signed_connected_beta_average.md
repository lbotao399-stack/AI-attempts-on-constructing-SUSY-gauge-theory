# A signed connected response estimate at the original thermal cut

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/connected_thermal`.
Task `cliff40-15`, Issue 149; independent continuation of PR 166.
Scientific input: `2ba2f6970e4f4ab87f25911f5f1dcb94287b9151`.
This packet is separate from the mass-response work in PR 206.

## 1. Claim and exact scope

Retain the original Wilson--Majorana theory, signed source,
`3|N`, `N>=36`, `t=N/3`, `|m|<=1/2592`, and `beta>=4`.
The mass and period are fixed during each coupling integral below.
Use the original timeslice sum `chi_t`, point probe `chi(0)`, and
spinor readout `ell_2(G)=tr(C gamma_0 G)` from [1, section 6].
Both occurrences of the current are the full electric plus magnetic
current, in their original fermionic order. The plaquette sum below
contains all `6N^4` four-dimensional plaquettes.

The integration variable `beta'` is the physical common coupling;
every expectation and `c_2` inside that integral is evaluated at
`beta'`, with the same original cut and mass. Then

\[
\begin{aligned}
\left|\frac1{6N^4\beta}\int_\beta^{2\beta}
\left[
\frac{\ell_2\!\left(\left\langle
\chi_t\chi(0)^T\sum_p(1-\tfrac12\operatorname{tr}U_p)
\right\rangle_m\right)}{c_2(t)}
-\left\langle\sum_p(1-\tfrac12\operatorname{tr}U_p)\right\rangle_m
\right]d\beta'\right|
\le
\frac{(2^{43}+2^7)[1+\log(1+2\beta)]}{6\beta}.
\end{aligned}
\tag{1}
\]

There is also a shrinking relative coupling window:

\[
\begin{aligned}
\left|\frac1{6N^4\sqrt\beta}\int_\beta^{\beta+\sqrt\beta}
\left[
\frac{\ell_2\!\left(\left\langle
\chi_t\chi(0)^T\sum_p(1-\tfrac12\operatorname{tr}U_p)
\right\rangle_m\right)}{c_2(t)}
-\left\langle\sum_p(1-\tfrac12\operatorname{tr}U_p)\right\rangle_m
\right]d\beta'\right|
\le
\frac{(2^{43}+2^7)[1+\log(1+\beta+\sqrt\beta)]}{6\sqrt\beta}.
\end{aligned}
\tag{2}
\]

The absolute value is **outside** the coupling integral. These are
estimates of a signed connected average. They do not bound its
absolute integrand or its value at one prescribed coupling.
They do not identify this full physical response with the local
same-bond tangent of the ordered electric remainder.

Both estimates concern the actual integrated separated current.
There is no unmarked trace in place of that current and no assumption
that its signed source defines a positive measure on gauge fields.
The scalar partition is estimated only to normalize the same full
current. All original thermal arcs and electric/magnetic interference
are retained.

## 2. Imported complete-current statements

The complete physical transfer representation [1, equation (7)] is

\[
N^3Z_Nc_2(t)=
\sum_a\left\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2.
\tag{3}
\]

The norm is Hilbert--Schmidt on the full physical space and sums
all four original spinor outputs. The marked current is summed
before its norm is taken, so both interference terms remain.
The potential-centered and kinetic-centered forms of the transfer
are related by the original common polar unitary; the whole
current transforms with it. Norms, spectra and physical traces in
this proof are unchanged by that common transformation.

The complete canonical density and transfer scale obey [2,
equations (5), (14)]

\[
e^{-24N^3}I\le F_m^{\mathrm{can}}\le e^{36N^3}I,
\qquad
\|T\|\le
\lambda_0(\beta)^{3N^3}e^{18N^3}(m+7)^{6N^3},
\qquad
\lambda_0(\beta)=\frac{2e^{-\beta}I_1(\beta)}\beta<1.
\tag{4}
\]

The same complete four-row mark satisfies [2, equations (4), (11)]

\[
\begin{aligned}
\sum_a\|T_{\chi_a}\|_2^2
&\ge \exp\{-2^{31}N^3[1+\log(1+\beta)]\},\\
\sum_a\|T_{\chi_a}\|_2^2
&\le \exp\{1096N^3[1+\log(1+\beta)]\}.
\end{aligned}
\tag{5}
\]

For the upper bound, the potential-centered mark is its complete
middle from [2, equation (4), s=1], multiplied on each side by
`(v F_m^can)^(1/2)`. The two outer norms cost at most
`exp(36 N^3)`. The middle norm costs at most
`exp(512 N^3[1+log(1+beta)])`. Squaring gives the displayed
coefficient `2(36+512)=1096`.

Finally, the same-current negative moment and propagation estimates
[2, equations (15), (17)] give

\[
\begin{aligned}
N^3Z_Nc_2(t)\ge{}&
\left[\lambda_0^{3N^3}e^{18N^3}(m+7)^{6N^3}\right]^{N-4}\\
&\times\exp\left\{
-\left[2^{31}+2^{43}(N-4)\right]
N^3[1+\log(1+\beta)]\right\}.
\end{aligned}
\tag{6}
\]

The exponent is exactly `N-4` for the original unpadded two-step
mark. In particular, (6) does not use the norm of a mark with a
different number of transfer factors. Both original arc lengths
in (3) remain in the positive spectral propagation proof imported
from [2]. The product `2048*2^32=2^43` is the only numerical
coarsening of that moment exponent here.

## 3. Explicit physical partition normalization

First, normalized SU(2) Haar measure in the class angle gives the
following lower bound. Here `u` is only the class-angle integration
variable:

\[
\begin{aligned}
\int_{\arccos(\operatorname{tr}U/2)\le r}dU
&=\frac2\pi\int_0^r\sin^2u\,du
\ge\frac{8r^3}{3\pi^3},\qquad 0\le r\le\pi/2,\\
\lambda_0(\beta)
&\ge\frac{8e^{-1/2}}{3\pi^3}\beta^{-3/2},\\
-\log\lambda_0(\beta)
&\le\frac72+\frac32\log\beta.
\end{aligned}
\tag{7}
\]

The Haar bound uses `sin u>=2u/pi`. For the second line restrict
the positive one-link Wilson integral to class angle at most
`1/sqrt(beta)` and use `1-cos u<=u^2/2`. For the last line,
`pi<22/7`, `3 pi^3/8<12`, and `exp(3)>12` suffice.

For a lower bound on the actual physical partition, use the
kinetic-centered transfer `T=K^(1/2)vF_m^can K^(1/2)` and the
normalized vector with constant gauge function and the full
canonical Fock vacuum. This is an invariant vector in the
original physical Hilbert space. It is only a variational test
for the partition; no field or occupation is removed from T or
the current. K acts on that vector by `lambda_0^(3N^3)`.

Consider the positive spatial gauge integral in this expectation.
If every spatial link has class angle at most `1/(4 sqrt(beta))`,
the class angle of each complete four-link plaquette is at most
`1/sqrt(beta)`. Thus each spatial Wilson plaquette costs at most
`1/(2 beta)`. There are `3N^3` spatial plaquettes and `3N^3`
spatial links. Equation (7) then gives

\[
\int v(U)\,dU
\ge e^{-3N^3/2}
\left(24\pi^3\beta^{3/2}\right)^{-3N^3}.
\tag{8}
\]

The lower bound in (4), the stated invariant test vector, and
scalar Jensen for its full spectral measure under `x -> x^N`
give

\[
\begin{aligned}
Z_N\ge{}&\lambda_0^{3N^4}
\exp\left\{-N^4\left[
\frac{51}2+3\log(24\pi^3)+\frac92\log\beta
\right]\right\}\\
\ge{}&\lambda_0^{3N^4}
\exp\left\{-\frac{93}2 N^4[1+\log(1+\beta)]\right\}.
\end{aligned}
\tag{9}
\]

Indeed `24 pi^3<768<exp(7)`, so the constant term is less than
`51/2+21=93/2`. The coefficient of `log beta` is `9/2`.

For the upper bound, the full kinematic trace of T has diagonal
kinetic kernel one. The full Fock dimension is `2^(6N^3)`, and
the upper density bound in (4) therefore gives
`Tr_phys T<=Tr_kin T<=exp(42N^3)`. Apply the operator scale in
(4) to `T^(N-1)`. Since `m+7>1`, (7) proves

\[
\begin{aligned}
Z_N\le{}&
\left[\lambda_0^{3N^3}e^{18N^3}(m+7)^{6N^3}\right]^N
\exp\left\{N^3\left[\frac{69}2+\frac92\log\beta\right]\right\}.
\end{aligned}
\tag{10}
\]

The partition trace in (9)--(10) is its original normalization.
Neither inequality replaces the current numerator in (3).

## 4. Logarithmic envelope for the actual complete current

Apply (4) directly to both full arc powers in (3), and then use
(5) and (9). The three exact scalar costs are:

* `36 N^3(N-4)` from the nonkinetic part of the transfer scale;
* at most `42 N^3[1+log(1+beta)]` from `lambda_0^(-12N^3)`;
* `1096 N^3[1+log(1+beta)]` from the same complete mark.

Consequently

\[
\begin{aligned}
\log c_2(t)
&\le\left[\frac{165}2+\frac{1138}{N}\right]
N^4[1+\log(1+\beta)]\\
&\le\frac{1027}{9}N^4[1+\log(1+\beta)]\\
&\le2^7N^4[1+\log(1+\beta)].
\end{aligned}
\tag{11}
\]

The factor `1/N^3` from (3) has only decreased this upper bound.
For the lower bound combine (6) and (10). The inverse fourth
power of the transfer scale is at least `exp(-144N^3)`, because
the scale is at most `exp(36N^3)`. Also `3 log N<=N^3` for
`N>=1`. It follows that

\[
\begin{aligned}
-\log c_2(t)
&\le\left[2^{31}+\frac{359}2+2^{43}(N-4)\right]
N^3[1+\log(1+\beta)]\\
&\le2^{43}N^4[1+\log(1+\beta)].
\end{aligned}
\tag{12}
\]

The last coefficient comparison is the exact inequality
`2^31+359/2<2^45`. Thus the actual complete current obeys

\[
\boxed{
e^{-2^{43}N^4[1+\log(1+\beta)]}
\le c_2(N/3)
\le e^{2^7N^4[1+\log(1+\beta)]}.}
\tag{13}
\]

These coarse scalar envelopes are a means of estimating the
connected primitive below. They are not a relative estimate of
the ordered electric Ward operator and carry no new completion
credit on their own.

## 5. Connected integration, without discarding the signed source

The exact physical identity [1, equation (16)] is

\[
\partial_\beta\log c_2(t)=
-\frac{\ell_2\!\left(\left\langle
\chi_t\chi(0)^T\sum_p(1-\tfrac12\operatorname{tr}U_p)
\right\rangle_m\right)}{c_2(t)}
+\left\langle\sum_p(1-\tfrac12\operatorname{tr}U_p)\right\rangle_m.
\tag{14}
\]

The four-dimensional finite Grassmann integral is entire in beta
before division by its physical partition. Equations (9) and
(13) make the two denominators strictly positive on the real
interval in question. Thus the fundamental theorem of calculus
applies to (14) with all source orders retained.

For either upper endpoint `2 beta` or `beta+sqrt(beta)`, the
integral of the bracket in (1) or (2) equals exactly the lower
endpoint value of `log c_2(t)` minus its upper endpoint value.
By (11)--(12), its absolute value is no larger than
`(2^43+2^7) N^4` times `1+log(1+upper endpoint)`.
Division by `6N^4` and the respective interval length proves
(1)--(2).

At the requested lower endpoint `beta=4 log N`, the right sides
are respectively

\[
\frac{(2^{43}+2^7)[1+\log(1+8\log N)]}{24\log N}
\longrightarrow0,
\tag{15}
\]

and

\[
\frac{(2^{43}+2^7)
[1+\log(1+4\log N+2\sqrt{\log N})]}{12\sqrt{\log N}}
\longrightarrow0.
\tag{16}
\]

For (16), `beta>=4` implies `beta+sqrt(beta)<=3 beta/2`;
the elementary exact limit `log(1+x)/sqrt(x)->0` proves the
statement. The relative width of its coupling interval is exactly
`1/(2 sqrt(log N))`. These are uniform signed-average limits
on the original mass cap; no mass derivative or mass-response
premise from PR 206 enters.

## 6. What this estimate does not close

The source in (14) is the **full physical beta response**. It
contains all the distinct-bond, magnetic, spatial-potential,
outer-half-power, thermal-arc and partition terms explicitly
listed in [1, equations (1)--(15)]. It is not the isolated
same-bond kinetic tangent in [3, equations (7)--(9)].

No estimate above controls the difference between those two
expressions. In particular the full source double commutators
from [3] and the additional physical-response terms are not
eliminated. A small signed coupling average does not bound the
integrand at `beta=4 log N`, nor its absolute integral. Choosing
a coupling elsewhere in the interval would not prove the
requested exact coupling law. Neither an original numerator
sign nor an admissible tuned-mass sequence follows.

Accordingly no original scored leaf is claimed. The score remains
40.44, and the ledger, criteria, weights and assessments are not
edited. This is a bounded connected-response result that retains
the actual current, not a completed electric Ward comparison.

## Sources, checks and attribution

All source paths below are read at immutable input
`2ba2f6970e4f4ab87f25911f5f1dcb94287b9151`.

1. `b08_relative_ordered_20261129/thermal/physical_beta_response_at_original_cut.md`:
   full beta response, both thermal arcs, complete interference,
   signed-integral identity and the exact limits of the local tangent.
2. `b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md`:
   complete-density bounds, complete-current upper/lower anchors,
   negative transfer moment and full two-arc propagation.
3. `b08_relative_ordered_20261129/symbol/complete_ordered_source_tangent.md`:
   full same-bond tangent and score/source double commutators.

`verify_signed_connected_beta_average.py` checks exact rational
constants, all normalization powers, volume-uniform coefficient
comparisons, and the two connected-average substitutions. These
finite checks do not evaluate the physical integral or certify
the missing pointwise Ward estimate. The analytic inequalities
above and inherited proof hypotheses require separate review.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/connected_thermal`.
