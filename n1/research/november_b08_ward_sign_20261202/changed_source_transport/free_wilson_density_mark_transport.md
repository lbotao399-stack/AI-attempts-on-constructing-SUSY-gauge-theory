# The actual two-incident Wilson density mark has growing inverse-arc conjugates

2 December 2026. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/source_transfer`. Task `cliff40-16`, Issue #150; Wilson–Majorana B08.3.3.
Input main: `496b64b7c802cf87e13431a8b22630ea45a352a2`.

**Proved scope.** At a flat spatial Wilson slice, the actual two-incident
current derivative has bounded balanced density norm but exponentially growing
inverse-arc conjugation. Equations (8) and (10) are explicit lower bounds on
the full original fermion Fock space, retaining all `6N^3` modes and all
spectator states. The same operator lower bound holds for the essential
supremum of the corresponding gauge-dependent multiplication operator.
This rejects a uniform bounded-conjugation shortcut. It gives no sign of the
interacting Ward numerator and requests no construction credit.

## 1. Original normalization and actual current derivative

Use the canonical density in [the signed-mass transfer boundary, equations
(1)–(2)][density] and the complete derivative of [the source response
theorem, equations (21)–(23)][response], read at
`7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`, blob
`30eacc3a0a63b289689f6081e673376358205ea8`:

\[
\begin{aligned}
F_m^{\rm can}
&=e^{-c^TA_{\rm can}c/2}\det B_m\,\Gamma(B_m^{-1})
 e^{-c^\dagger A_{\rm can}^\dagger(c^\dagger)^T/2},\\
B_m&=(m+4)I-\frac12\sum_{i=1}^3(T_i+T_i^\dagger),\\
A_{\rm can}&=\frac i2\sum_{i=1}^3(\epsilon\sigma_i)(T_i-T_i^\dagger).
\end{aligned}
\tag{1}
\]

Here `c` contains every canonical annihilator and `Gamma` includes every
occupation number. The tensor `epsilon` has `epsilon_12=1`. The spatial
period is even, `m>-1`, and the unmarked spatial links are all the identity.
Then `B_m>0`; the full density, its powers and its inverse are well defined.
These inverses are not inverses of a background many-time Majorana matrix.

The derivative is precisely the original electric-current derivative
`D_1^3=L_(0,1)^3+R_(-e_1,1)^3`, containing both incident links. Its generator
is `T_3=-i sigma_3/2`; on real adjoint colors

\[
\operatorname{ad}(T_3)=
\begin{pmatrix}0&-1&0\\1&0&0\\0&0&0\end{pmatrix},
\qquad
\epsilon\sigma_1=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
\tag{2}
\]

Both derivatives change the corresponding link in the same generator
direction at the flat field. The left/right distinction is retained in the
original definition; there it gives this same tangent at the identity.

## 2. Exact full-matrix Fourier entries

Take the permitted self-inverse momentum `p=(pi,pi,pi)` and two modes with
this momentum, the first canonical spin, and respectively colors `2` and `1`.
The original one-particle symbol has

\[
B_m(p)=(m+7)I,\qquad A_{\rm can}(p)=0.
\tag{3}
\]

The second equality follows from all three sines vanishing. Translation
invariance of the entire pairing matrix permits only pairs `k,-k`; therefore
these selected modes have no unmarked pairing with any other momentum either.
No original mode is removed.

For one bond from `x` to `x+e_1`, the literal full-site derivatives are

\[
\begin{aligned}
D_eB_m&=-\frac12\operatorname{ad}(T_3)
 (|x\rangle\langle x+e_1|-|x+e_1\rangle\langle x|),\\
D_e(T_1-T_1^\dagger)&=\operatorname{ad}(T_3)
 (|x\rangle\langle x+e_1|+|x+e_1\rangle\langle x|).
\end{aligned}
\tag{4}
\]

Use unit Fourier vectors with coefficient `N^(-3/2)` at each site. The
number-matrix reading in the same momentum is proportional to
`exp(ip_1)-exp(-ip_1)=0`. The pairing reading uses a bilinear Fourier
transform, so at its two equal momenta the two endpoint terms add:

\[
\begin{aligned}
(D_eA_{\rm can})_{p\uparrow2,p\uparrow1}
&=\frac{i}{2N^3}(\epsilon\sigma_1)_{11}
  (\operatorname{ad}(T_3))_{21}
  e^{2ip\cdot x}(e^{ip_1}+e^{ip_1})\\
&=-\frac{i}{N^3}.
\end{aligned}
\tag{5}
\]

At `x=-e_1`, the factor `exp(-2ip_1)` equals one. Consequently the incoming
and outgoing contributions add for the **actual** two-incident derivative:

\[
\boxed{
(D_1^3B_m)_{p\uparrow2,p\uparrow1}=0,
\qquad
(D_1^3A_{\rm can})_{p\uparrow2,p\uparrow1}=-\frac{2i}{N^3}.}
\tag{6}
\]

This choice avoids an important cancellation. A single-link number mark
between momenta zero and `(pi,0,0)` is nonzero, but its two-incident sum is
zero because its incoming phase is minus one. That cancelled number mark
cannot be used as a witness for the original current derivative. Equation
(6) is a different, surviving pairing mark, with the original two canonical
spin positions and all adjoint colors still in the operator.

## 3. Exact matrix element with all remaining Fock states retained

Order the two distinguished modes first, solely for stating matrix elements.
Their occupations `00,10,01,11` give the exact tensor factorization

\[
F_m^{\rm can}
=\operatorname{diag}\big((m+7)^2,m+7,m+7,1\big)\otimes F_{\rm rest}.
\tag{7}
\]

The full positive `F_rest` contains the other `6N^3-2` canonical modes,
with all of their pairing and occupation states. At finite spatial volume
it has a complete positive-eigenvalue basis.

To compute the distinguished matrix element, differentiate the two pairing
exponentials in (1). Annihilation quadratics commute with each other, so the
left derivative is the full left pairing factor times
`-c^T(D_1^3A_can)c/2`; the creator derivative is its adjoint. In the selected
two-mode sector the unmarked pairing factor is the identity. The two
antisymmetric entries combine as
`c_1 (D A)_12 c_2+c_2 (D A)_21 c_1=2(D A)_12 c_1c_2`.
The explicit `1/2` thus cancels exactly once.

The complete number-matrix derivative cannot change `00` into `11`.
A pairing derivative involving any other mode cannot change both selected
occupations while leaving the remaining state unchanged. Thus, for every
unit eigenvector `v` of `F_rest`, the off-diagonal balanced density derivative
between `|00,v>` and `|11,v>` has modulus
`2/((m+7)N^3)`. This computation is also obtained from the complete balanced
quadratic expression (22) of [response]. Its balancing factor `L`, with
`F=LL^dagger`, has polar unitary equal to the identity on these two unpaired
modes, tensored with the unitary on the rest. Passing to the positive
`F^(1/2)` balance leaves this off-diagonal coefficient unchanged.

The two full states have density eigenvalue ratio `(m+7)^2`, independently
of the eigenvalue on `v`. The forward and reverse matrix elements therefore
prove, for every real `s>=0`,

\[
\boxed{\begin{aligned}
&\left\|(F_m^{\rm can})^{-s}
 \left[(F_m^{\rm can})^{-1/2}(D_1^3F_m^{\rm can})
 (F_m^{\rm can})^{-1/2}\right](F_m^{\rm can})^s\right\|
 \ge\frac{2(m+7)^{2s}}{(m+7)N^3},\\
&\left\|(F_m^{\rm can})^{s}
 \left[(F_m^{\rm can})^{-1/2}(D_1^3F_m^{\rm can})
 (F_m^{\rm can})^{-1/2}\right](F_m^{\rm can})^{-s}\right\|
 \ge\frac{2(m+7)^{2s}}{(m+7)N^3}.
\end{aligned}}
\tag{8}
\]

The density derivative is even: `00` and `11` have the same fermion parity.
This is exactly the parity of the density mark that occurs when differentiating
an odd current; it does not delete its resulting cubic source terms.
Equation (8) concerns the single original color component `D_1^3F`.
It does not establish growth after the contracted odd current
`sum_j c^j D_i^j`, the full spinor and clover source combinations, or
restriction to the range of an actual physical source column.

The original two-incident Loewner estimate extends to every `m>-1`:
`||F^(-1/2)(D_1^3F)F^(-1/2)||<=12/(1+m)` [response, equation (23)].
Indeed its proof uses only `B_m>=(1+m)I`, the full derivative trace-norm
bounds `||D_1^3B_m||_1,||D_1^3A_can||_1<=8`, and the complete quadratic
formula. The number term is a complementary occupation sum, bounded by
`8/(1+m)`; the Hermitian pairing term costs half the antisymmetric trace
norm, hence `4/(1+m)`. Their sum is `12/(1+m)`. No smaller mass cap occurs
in that argument. The positive density in (1) exists on exactly the stated
range. At the proposed endpoint, (8) becomes

\[
\boxed{\quad m=-\frac12:
\qquad \|\text{either conjugate in (8)}\|
\ge\frac4{13N^3}\left(\frac{169}{4}\right)^s,
\qquad
\|F^{-1/2}(D_1^3F)F^{-1/2}\|\le24.\quad}
\tag{9}
\]

On the admitted subsequence `6|N`, both original arc choices
`s=(N/3-2)/2` and `s=(2N/3-2)/2` obey (9). The lower bound grows without
bound already on the shorter arc. No scalar normalization of the transfer
has been changed; any common positive scalar cancels from the conjugations.

The mark and positive powers are continuous in the finite set of spatial
links at each fixed `N,m,s`. For every positive error tolerance, an open Haar
neighborhood of the flat field retains the lower bound (8) minus that
tolerance. Hence (8) is also a lower bound on the essential supremum of the
corresponding gauge-multiplication norm. This is not only a measure-zero
point obstruction. The scalar spatial Wilson weight has zero first derivative
at the flat configuration, so replacing `F` by its original scalar multiple
`vF` yields the same flat balanced mark and conjugation witness.

## 4. The full free antiperiodic thermal trace also detects the growth

The ordinary Fock trace of `(F_m^can)^N` is the original free antiperiodic
fermion closure at the fixed identity gauge history. Sum the transition
`|00,v>` to `|11,v>` over **every** eigenvector of the remaining density in
the nonnegative trace of the conjugate's adjoint times itself. The entire
`Tr(F_rest^N)` cancels. The retained contribution gives exactly the lower bound

\[
\begin{aligned}
&\frac{\operatorname{Tr}\!\left[(F_m^{\rm can})^N
 \left((F_m^{\rm can})^{-s}
 (F_m^{\rm can})^{-1/2}(D_1^3F_m^{\rm can})
 (F_m^{\rm can})^{-1/2}(F_m^{\rm can})^s\right)^\dagger
 \left((F_m^{\rm can})^{-s}
 (F_m^{\rm can})^{-1/2}(D_1^3F_m^{\rm can})
 (F_m^{\rm can})^{-1/2}(F_m^{\rm can})^s\right)\right]}
 {\operatorname{Tr}[(F_m^{\rm can})^N]}\\
&\quad\ge\frac{4(m+7)^{4s}}{(m+7)^2N^6}
 \frac{(m+7)^{2N}}{(1+(m+7)^N)^2}
 \ge\frac{(m+7)^{4s}}{(m+7)^2N^6}.
\end{aligned}
\tag{10}
\]

The probability factor is at least `1/4`, since `m+7>6` and
`(1+(m+7)^(-N))^2<=4`. All other contributions remain nonnegative in the
left side. No rest eigenstate is omitted from the normalized trace. In
particular its lower bound at `m=-1/2` is
`4(169/4)^(2s)/(169N^6)`.

Neither (8) nor (10) is an assertion about the full gauge transfer
`T=M_g K M_g` or its physical Gauss projection. Gauge convolution and gauge
integration are absent from this fixed-history free calculation. The
ordinary trace here is on the full canonical fermion space, not a substituted
physical denominator. The proposed shortcut is invalid even at this earlier
operator stage; the actual interacting current estimate remains a separate
problem.

### 4.1 A bounded logarithmic generator survives

The coordinating agent `/root` proposed this positive companion; the author
checked it from the same complete Loewner estimate. The derivative of the
matrix logarithm has its exact resolvent expression

\[
D_1^3\log F_m^{\rm can}
=\int_0^\infty(F_m^{\rm can}+uI)^{-1}(D_1^3F_m^{\rm can})
                   (F_m^{\rm can}+uI)^{-1}\,du.
\tag{10a}
\]

Congruence of the two Loewner inequalities and integration give

\[
-\frac{12}{1+m}I\le D_1^3\log F_m^{\rm can}
\le\frac{12}{1+m}I,
\qquad
\boxed{\|D_1^3\log F_m^{\rm can}\|\le\frac{12}{1+m}.}
\tag{10b}
\]

For each positive eigenvalue `f`, the required integral is exactly
`integral_0^infinity f/(f+u)^2 du=1`; thus the operator integral is `I`.
There is no estimate by the smallest full-density eigenvalue. All canonical
modes and all occupation states are retained, and the bound is independent
of their number. At `m=-1/2` it is 24.

The same computation for a single bond gives `6/(1+m)`. Integration along
paths changing finitely many original bonds gives

\[
\|\log F_m^{\rm can}(U)-\log F_m^{\rm can}(V)\|
\le\frac6{1+m}\sum_{e\,\mathrm{changed}}\operatorname{length}(U_e\to V_e),
\tag{10c}
\]

where length uses the original unit Lie-generator convention. This concerns
these two full canonical densities at the same mass. It is not a statement
about the logarithm of the gauge-convolved physical transfer.

The distinguished off-diagonal logarithmic derivative can be read exactly
from the divided difference. Its modulus is

\[
\frac{2}{N^3}\frac{\log((m+7)^2)}{(m+7)^2-1}
=\frac{4\log(m+7)}{N^3((m+7)^2-1)}
=\frac{16\log(13/2)}{165N^3}\quad(m=-1/2).
\tag{10d}
\]

The common rest eigenvalue cancels in the divided difference. Thus a bounded
logarithmic derivative and growing inverse-arc conjugates coexist for the
same actual mark. Equation (10b) supplies a valid bound on the generator;
it does not imply the source-relative estimate below.

## 5. The exact two-arc source condition remains unchanged

The relevant original thermal form is

\[
\langle\Phi,\Psi\rangle_t
=\frac1{N^3Z_N}\sum_a\operatorname{Tr}
 \left[T^{N-t-2}T_{\Phi_a}^\dagger T^{t-2}T_{\Psi_a}\right].
\tag{11}
\]

For the complete changed sources in the native heavy-spin identity, a
sufficient source-relative estimate compares their whole Gram with the
original source-plane Gram. In the complete physical eigenbasis of `T`,
this is exactly

\[
\begin{aligned}
&\sum_{a,r,s}\lambda_r^{t-2}\lambda_s^{N-t-2}
 \left|\left\langle r,T_{\mathcal R(v),a}s\right\rangle\right|^2\\
&\qquad\le\varepsilon^2\sum_{a,r,s}
 \lambda_r^{t-2}\lambda_s^{N-t-2}
 \left|\left\langle r,T_{\Phi(v),a}s\right\rangle\right|^2
 \quad\text{for every complex source coefficient vector }v.
\end{aligned}
\tag{12}
\]

Here `Phi(v)` is the complete original linear combination, and `R(v)` its
specified complete changed-source combination with the same coefficients.
Both original arcs, every physical state and all output spinors occur in
(12). It is the literal positive-form Gram criterion, not an assertion that
it holds. It is stronger than necessary for a chosen mixed readout, but
Cauchy–Schwarz makes it a valid sufficient supplier.
This controls the specified source errors only. Converting that control
into a compact normalized two-by-two matrix margin still requires the
actual source frame's conditioning and orientation. In particular,
`epsilon<1/4` in (12) does not itself imply a normalized compact matrix
error below `1/4`, or a negative Ward numerator.

If an exact derivation gives `T_R=R_L T_Phi+T_Phi R_R`, then the complete
transported column is exactly

\[
\begin{aligned}
T^{(t-2)/2}T_{\mathcal R}T^{(N-t-2)/2}
={}&\left(T^{(t-2)/2}R_LT^{-(t-2)/2}\right)
       \left(T^{(t-2)/2}T_\Phi T^{(N-t-2)/2}\right)\\
&+\left(T^{(t-2)/2}T_\Phi T^{(N-t-2)/2}\right)
       \left(T^{-(N-t-2)/2}R_RT^{(N-t-2)/2}\right).
\end{aligned}
\tag{13}
\]

The inverse factors need their actual closed-domain estimates. Bounds on
`R_L,R_R` alone do not bound their transported conjugates. Bounds restricted
to the ranges of the full actual source columns might still suffice; no
failure of those weaker physical estimates follows from (8).

The November QCD definition [Calibration.Transported][calibration], at
`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`, requires transport of the actual
marked density before reading its ratio at the calibration scale.
`SourceRead.TaperHol.test` does not replace that requirement by a bound on a
local untransported factor. This calculation identifies a concrete reason
that the missing transfer step cannot be removed in the native Wilson algebra.

## 6. Novelty, exact checks, and remaining scope

This result is distinct from PR #268's
`x2a_spatial_action_source_obstruction.md` (a connected anisotropic action
response) and `ODD_CUBIC_COVARIANT_PATH_OVERLAP.md` (a zero of an internal
momentum block average). It uses neither of those obstructions. The pairing
term in (6) survives the physical two-incident derivative precisely where
the tempting longitudinal number witness cancels.

The adjacent standard-library verifier checks the literal spatial derivatives,
all eight zero-sine corners, the canonical spin/color entries, the cancelled
number-mark control, all four selected occupation states and their CAR, the
complete pairing derivative, both conjugation directions, arbitrary positive
spectator eigenvalues and their exact thermal cancellation, and rational
bounds at the original clocks. Its matrix fixtures are finite algebra checks;
Sections 1–4 establish the full-period and full-spectator statements.

The first remaining physical supplier is (12), or a sharper original mixed
readout estimate, after the original gauge integration and physical projection.
No negative endpoint, common-coupling threshold, critical trajectory, external
human review, Lean certification, or score increase is asserted.

[response]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/current/sources/polynomial_full_current_response.md
[haar]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/current/local_haar_current_transport.md
[calibration]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean

[density]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md
