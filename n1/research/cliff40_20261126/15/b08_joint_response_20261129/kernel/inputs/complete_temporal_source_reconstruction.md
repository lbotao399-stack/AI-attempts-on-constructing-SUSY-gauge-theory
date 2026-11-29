# Exact temporal reconstruction at the original separated-current cut

29 November 2026 UTC. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/transfer_bracket_33`. Issue 149, task `cliff40-15`.
Immutable input: PR 213, `066aca08ef3b653ea76d64cfd999979e05a1c9ae`,
tree `28cc97804f53363e8c81a2e6c402207dab123afe`.

**Result and scope.** Exact three-step temporal blocking admits a bounded,
positive reconstruction of the original fine centered difference, on the
same full thermal current norm. Its sharp norm factor is `1/3`; the
original complete-current quadratic factor lies strictly between zero
and `1/3`. All statements hold at the actual prescribed coupling.
The reconstruction has zero error because the complete source is
retained. It does not evaluate a signed Ward endpoint or construct a
tuned mass. No new acceptance credit is claimed.

## 1. Unchanged physical source and domain

Keep the original kinetic transfer `T`, the complete two-step marked
source `T_{chi_a}`, physical partition `Z_N`, and readout `c_2(t)` from
the immutable source theorems [1–4]. The index `a` remains the original
four-spinor output; it is not expanded. Throughout,

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le\frac1{2592},\qquad
g_N^2=\frac1{\log N},\qquad\beta_N=4\log N.
\tag{1}
\]

The full transfer is positive and injective at these parameters.
Indeed the original hopping parameter lies in `(0,1/6)` and every
Wilson convolution coefficient is strictly positive [2]. Thus its
imaginary powers `T^{is}` are unitaries on the complete kinetic space
and preserve the physical space. They require no inverse transfer
estimate. The full trace and all representations remain.

The inherited exact current normalization is

\[
\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2=N^3Z_Nc_2(t)>0.
\tag{2}
\]

The squared norm sums a complete physical input basis and the complete
kinetic output norm. In particular it does not discard a charged
intermediate output. For gauge-invariant current sources the whole
column preserves the physical space. Both original unequal thermal
arcs in (2) are retained.

The kinetic representative and the positive density-centered
representative used in [4,5] are related by the unitary polar factor
of `(vF_m^{can})^{1/2}K^{1/2}` [1, section 2]. Transport `T` and
every complete marked strip together by that same unitary. It
intertwines the gauge action and preserves the complete physical
trace. In particular the current normalization and noncommutation
statement used below transport together; marks from different
representatives are never mixed in one formula.

The source map is the full joint Berezin coefficient, including every
odd-source sign and coincident contact [1, equation (9); 2, section 2].
Composing three exact transfer steps composes those complete source
kernels. It neither divides by a background Pfaffian nor replaces it
by its modulus. It is not a claim that `T^3` has a local Wilson action
with only a changed scalar mass.

## 2. Positive integral that reconstructs the fine difference

For any complete bounded marked source `O`, consider the map

\[
\mathcal O\longmapsto
\int_{\mathbb R}
\frac{\sqrt3\;T^{is}\mathcal O T^{-is}}
{12[\cosh(\pi s/3)+1/2]}\,ds.
\tag{3}
\]

For a generic bounded operator (3) is a weak-operator integral,
equivalently the vectorwise strong integral. The same formula defines
a Bochner integral on the Hilbert–Schmidt columns in (2). Norm
continuity on arbitrary bounded operators is not assumed. Its
scalar kernel is positive, even, integrable, and
has total integral `1/3`. Explicitly,

\[
\begin{aligned}
\int_{\mathbb R}
\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
&=\frac{\sqrt3}{4\pi}
\int_{-1}^{1}\frac{4\,du}{3+u^2}\\
&=\frac{\sqrt3}{4\pi}\frac8{\sqrt3}
\arctan\frac1{\sqrt3}=\frac13.
\end{aligned}
\tag{4}
\]

Here the integral change is `u=tanh(pi s/6)`; it changes no physical
integration variable. The complete scalar Fourier calculation is

\[
\int_{\mathbb R}
\frac{\sqrt3\,e^{isE}\,ds}
{12[\cosh(\pi s/3)+1/2]}
=\frac{\sinh E}{\sinh(3E)}
=\frac1{3+4\sinh^2E}.
\tag{5}
\]

At `E=0`, the middle expression means its continuous value `1/3`.
For completeness, for `E>0` integrate
`exp(3 i E z/pi)/(cosh z+1/2)` around the rectangle of height `2 pi i`.
The two residues occur at `2 pi i/3` and `4 pi i/3`. Letting the two
vertical sides tend to infinity gives exactly

\[
(1-e^{-6E})\int_{\mathbb R}
\frac{e^{3iEy/\pi}}{\cosh y+1/2}\,dy
=\frac{4\pi}{\sqrt3}(e^{-2E}-e^{-4E}).
\tag{6}
\]

Rescaling `y=pi s/3` proves (5) for positive `E`. Evenness proves
the negative case, and (4) proves the zero case. The algebraic identity
in (5) is `sinh(3E)=3 sinh E+4 sinh^3 E`.

Use the complete spectral functional calculus of left and right
multiplication by `T`. At their positive spectral values
`lambda_r,lambda_s`, (3) has multiplier

\[
\frac1{(\lambda_r/\lambda_s)^2+1+
              (\lambda_s/\lambda_r)^2}.
\tag{7}
\]

Every spectral value and every zero energy difference is included.
No original source or spinor is restricted in obtaining (7).

The exact original centered derivative [3, equation (4)] and its
three-step counterpart consequently satisfy

\[
\boxed{\begin{aligned}
&T^{(t-4)/2}
\frac{T^2T_{\chi_a}-T_{\chi_a}T^2}{2}
T^{(N-t-4)/2}\\
&=\int_{\mathbb R}
\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
T^{is}\left[
T^{(t-8)/2}
\frac{T^6T_{\chi_a}-T_{\chi_a}T^6}{2}
T^{(N-t-8)/2}\right]T^{-is}.
\end{aligned}}
\tag{8}
\]

To verify all powers without a time-spacing substitution, divide each
spectral multiplier in (8) by the common factor belonging to the
original column in (2). The left multiplier is
`sinh(log(lambda_r/lambda_s))`; the right multiplier before the
integral is `sinh(3 log(lambda_r/lambda_s))`. Equation (5) gives exact
equality. The signs of both centered terms and both arcs agree with
the inherited fine-step mark.

Both sides of (8) are Hilbert–Schmidt by the inherited bounded
two-step source and trace-class transfer bounds. Specifically,
`(t-8)/2>=2` and `(N-t-8)/2>=8` in (1). Each term on the right has
enough original positive transfer powers on both sides of its bounded
mark. Existence of the right side is not inferred from existence of
the fine commutator alone. Strong continuity of the unitary action on
Hilbert–Schmidt columns and (4) justify the integral. All domain
statements hold also for odd admitted periods.

## 3. A relative contraction using exactly the original current signal

The imaginary-power action in (3) commutes with both real thermal
weights. It is unitary for the complete weighted thermal inner product
whose squared norm is (2). Its even integral is selfadjoint there.
Equation (7), rather than positivity of the scalar kernel alone,
proves positivity as an operator on that inner-product space.

For every nonzero column its quadratic form is positive and at most
one third of its original squared norm. Equality at the upper end
requires the complete source to commute with `T`. Applying this to
the unchanged physical current gives the explicit relative bound

\[
\boxed{
0<
\frac{\displaystyle
\sum_a\int_{\mathbb R}
\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
\operatorname{Tr}_{\rm phys}\!\left[
T^{N-t-2}T_{\chi_a}^{\dagger}
T^{t-2+is}T_{\chi_a}T^{-is}\right]
}{N^3Z_Nc_2(t)}
<\frac13.}
\tag{9}
\]

The numerator is real because the map is selfadjoint; pairing the
two values `s` and `-s` gives the same fact directly. The lower bound
uses the strictly positive multiplier (7) and the nonzero current in
(2). The strict upper bound uses the already proved actual-model
identity `[T,T_chi]!=0`, for every parameter in (1), from [5,
equation (2)]. That strictness is imported and is not credited again.
Its exact scalar deficit is

\[
\frac13-\frac1{3+4\sinh^2E}
=\frac{4\sinh^2E}{3(3+4\sinh^2E)}.
\tag{10}
\]

No positive cutoff-uniform rate for this deficit follows. In
particular, (9) retains the entire unknown decay of `c_2(t)` in its
denominator; it introduces no unmarked partition ratio.

There is also an explicit lower bound in terms of the original
centered-current norm. Normalize the complete nonnegative spectral
weights of (2) to total mass one. The expectation of `sinh^2 E` is
exactly `[c_2(t-2)+c_2(t+2)-2c_2(t)]/[4c_2(t)]`. The function
`u -> 1/(3+4u)` has second derivative `32/(3+4u)^3>0` for `u>=0`.
Jensen's inequality therefore gives

\[
\frac{c_2(t)}{c_2(t-2)+c_2(t)+c_2(t+2)}
\le \text{the complete ratio in (9)}<\frac13.
\tag{10a}
\]

The exact scalar inequality in (10) also gives

\[
0<\frac13-\text{the complete ratio in (9)}
\le\frac{c_2(t-2)+c_2(t+2)-2c_2(t)}{9c_2(t)}.
\tag{10b}
\]

Every term in these bounds is an actual complete-current readout.
The finite first moment needed for Jensen is the original separated
commutator norm. These bounds do not assert that this moment is small
or known numerically at the prescribed coupling.

The norm contraction in (8) yields

\[
\begin{aligned}
&\sum_a\left\|
T^{(t-4)/2}\frac{T^2T_{\chi_a}-T_{\chi_a}T^2}{2}
T^{(N-t-4)/2}\right\|_2^2\\
&\quad\le\frac19\sum_a\left\|
T^{(t-8)/2}\frac{T^6T_{\chi_a}-T_{\chi_a}T^6}{2}
T^{(N-t-8)/2}\right\|_2^2.
\end{aligned}
\tag{11}
\]

The centered norm identity of the original source dictionary [3,4]
then gives, on those same complete traces,

\[
0<\frac{c_2(t-2)+c_2(t+2)-2c_2(t)}4
\le\frac{c_2(t-6)+c_2(t+6)-2c_2(t)}{36}.
\tag{12}
\]

All times in (12) are separated in the admitted domain. The factor
`1/3` in (8)–(11) belongs to the unscaled difference between times
three fine steps apart. If one instead calls the latter a derivative
per three-step time spacing, its additional factor is exactly `1/3`.
Equation (8) keeps the original fine derivative; it does not make
that coarse derivative the renormalization condition.

## 4. Exact composition and the original residue positions

The same scalar calculation with three replaced by nine gives

\[
\int_{\mathbb R}
\frac{\sin(\pi/9)e^{isE}}{18[\cosh(\pi s/9)+\cos(\pi/9)]}\,ds
=\frac{\sinh E}{\sinh(9E)}.
\tag{13}
\]

The ratio at zero is `1/9`. Composition of (3) for `T` and for `T^3`
equals the map in (13), applied to `T^{is} O T^{-is}`, because

\[
\frac{\sinh E}{\sinh(3E)}
\frac{\sinh(3E)}{\sinh(9E)}
=\frac{\sinh E}{\sinh(9E)}.
\tag{14}
\]

All three maps are bounded on the same complete weighted space.
This composition does not itself create a valid nine-step separated
current at every admitted period: its centered mark has width twenty
fine steps, so its positive-arc version requires `t>=20` and
`N-t>=20`. No such mark is used at `N=36`.

For exact temporal blocking the complete ordinary partition is
`Tr_phys (T^3)^(N/3)=Z_N`. The original source cut remains `t=N/3`
in fine units. In particular,

\[
\begin{aligned}
T^{t-2}
&=(T^3)^{\lfloor(t-2)/3\rfloor}
T^{t-2-3\lfloor(t-2)/3\rfloor},\\
T^{N-t-2}
&=(T^3)^{\lfloor(N-t-2)/3\rfloor}
T^{N-t-2-3\lfloor(N-t-2)/3\rfloor}.
\end{aligned}
\tag{15}
\]

The two remainder powers, the width-two current, the marked order,
and the complete thermal holonomy remain. An integer coarse separation
`N/9` is not assumed: `N/3` need not be divisible by three. Equations
(8) and (15) supply exact source transport for every residue class.
They supply no real-space renormalization-group closure.

## 5. Why the signed Ward bracket is still open

Selfadjoint positivity of (3) controls its quadratic form. It does not
orient a pairing of two distinct current or Ward columns. For example,
at the two exact transition ratios `2` and `4`, the multiplier (7) is

\[
\frac4{21},\qquad\frac{16}{273}.
\tag{16}
\]

If their complete coarse paired contributions are `1` and `-2`, the
unrotated coarse pairing is `-1`, whereas the reconstructed fine
pairing is

\[
\frac4{21}-\frac{32}{273}=\frac{20}{273}>0.
\tag{17}
\]

The adjacent exact verifier realizes (17) in an auxiliary full
`3 times 64` state transfer system with all six canonical modes, all
four original coherent output positions, the original `N=36,t=12`
unequal thermal arcs, and both orientations of every transition.
It is a method check, not an SU(2) Wilson configuration or a physical
endpoint evaluation. It tests precisely the invalid inference from
one unfiltered coarse signed pairing to the original fine signed
pairing.

Likewise, replacing the fine difference by one third of the coarse
difference does not have a proved small relative error. Its exact
transition-wise relative error is

\[
\frac{\sinh(3E)/3-\sinh E}{\sinh E}
=\frac43\sinh^2E\qquad(E\ne0).
\tag{18}
\]

It is unbounded as the transfer ratio varies. The filter reconstructs
the full derivative exactly; a small-error substitution of an easier
unfiltered current would require additional actual-source control.

The original raw numerator and determinant consequently remain

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2-
\widehat c_2\widehat\tau_1.
\tag{19}
\]

Each product in (19) still uses two independent complete physical
integrations. Four such integrations remain in a squared residual.
No single-history positivity is substituted. No correlated signed
central values, fixed-trajectory bracket, regular residual, or
determinant exclusion is obtained from (8) or (9).

The complete Ward defect makes the exact missing term explicit.
The inherited integrated physical-strip identity [6], including the
point-split cubic source and every coincident contact, is

\[
T_{B_0}^{(4)}
=-\frac{T^2T_{S_0}^{(2)}-T_{S_0}^{(2)}T^2}{2}
 -mTT_\chi^{(2)}T.
\tag{19a}
\]

Apply (8) to the complete `S_0` mark in (19a), rather than removing
the defect. The exact result at the original cut is

\[
\begin{aligned}
&T^{(t-4)/2}T_{B_{0,a}}^{(4)}T^{(N-t-4)/2}\\
&=-\int_{\mathbb R}
\frac{\sqrt3\,ds}{12[\cosh(\pi s/3)+1/2]}
T^{is}\left[
T^{(t-8)/2}
\frac{T^6T_{S_{0,a}}^{(2)}-T_{S_{0,a}}^{(2)}T^6}{2}
T^{(N-t-8)/2}\right]T^{-is}\\
&\quad-mT^{(t-2)/2}T_{\chi_a}^{(2)}T^{(N-t-2)/2}.
\end{aligned}
\tag{19b}
\]

This uses the full physical strip identity after its interior
integration. It is not an equality of unintegrated coincident source
polynomials. In particular its cubic response is retained, not
declared zero. The inherited `b_i` are the two original readouts of
the complete mass-independent field polynomial `B_0` against the
unchanged `chi` probe; their integrated values depend on the mass.
At the separated readout level, `s_i+b_i+mc_i=0` and
the original `S_0=gamma_0 chi-2T_0` give exactly

\[
\begin{aligned}
\frac{s_2\tau_1-s_1\tau_2}{c_2^2}
&=m\frac{c_1\tau_2-c_2\tau_1}{c_2^2}
 +\frac{b_1\tau_2-b_2\tau_1}{c_2^2},\\
2\frac{c_1\tau_2-c_2\tau_1}{c_2^2}
&=\frac{c_1\partial_0^c c_1-c_2\partial_0^c c_2}{c_2^2}
 +\frac{c_1b_2-c_2b_1}{c_2^2}.
\end{aligned}
\tag{19c}
\]

The known strict first term on the second line is the original
Wronskian [5]. The two displayed mixed full-defect terms have no
signed comparison supplied by (9). In (19b), replacing `S_0` by
`gamma_0 chi-2T_0` leaves the complete filtered electric `T_0`
column. The full-current self-pair inequality does not orient that
distinct column or prove its original response pair nonzero. Thus
the exact blocked Ward identity does not close the signed numerator
or determinant requirement; it identifies the full terms still
requiring an actual-model estimate.

## 6. Mass and gauge response are not frozen

Equations (3)–(15) hold separately at every admitted mass and coupling
for the full interacting `T` and full marked source. Both depend on
those parameters. For instance, even the unmarked blocked transfer
has the ordered derivative

\[
\partial_m(T^3)
=(\partial_mT)T^2+T(\partial_mT)T+T^2(\partial_mT).
\tag{20}
\]

Every marked source coefficient must also be differentiated. A
derivative of (3) has contributions from both imaginary powers as
well as from its source. This note asserts no separate bound for
those differentiated factors. Their norms in a long weighted thermal
space cannot be inferred from the fixed-mass contraction (9).

Instead, every rewritten physical readout is identically the original
raw Pfaffian/Berezin polynomial integral at each parameter. Its full
mass response and gauge response are therefore the already defined
ones, including all source insertions and the partition subtraction
when normalized. PR 211's coefficient bounds justify regularity of
those original readouts; they supply no sign in this proof. The
numerator and determinant in (19) are unchanged as functions, not
evaluated by a frozen-transfer derivative.

## 7. Verification, provenance and acceptance scope

`verify_temporal_reconstruction.py` performs exact rational checks of
the multiplier, three/nine-step composition, complete source adjoint,
both thermal arcs at `N=36,39,42`, source-normalized positivity and
contraction, the full finite comparison (17), and the failure of
freezing a mass-dependent filter. The finite source system is a
method check only. The analytic proof of the all-mode integral and
the physical bounds is (4)–(12). Source hash checks are recorded
separately from scientific checks.

The new calculation is the explicit bounded temporal reconstruction
and its complete same-current quadratic inequality. Positivity and
injectivity of the transfer, the complete source map, the current
normalization, fine derivative dictionary, and current noncommutation
remain imported results. No new endpoint leaf or tuned-family leaf
is established. The reviewed score stays `1011/25=40.44`.

All source paths, Git blobs and hashes are pinned in
`source_registry.json` at the input commit:

1. `full_transfer_source_frame.md`, blob
   `1b2c6356f66fca327975067dedbea06e9d0bf77d`.
2. `source_transfer_theorem.md`, blob
   `75324f1cb1179284b54652d2eb2dc8f16e2087a5`.
3. `actual_source_relative_boundary.md`, blob
   `581a54c6862332bd73c9f1849ca862529f1813e8`.
4. `physical_current_discrete_wronskian.md`, blob
   `fea56c07aefea11f69174a4652f3d9c40f340e37`, and
   `complete_current_absolute_normalization.md`, blob
   `ee87acb2932d1e72a5e80942dcbd982323f8d115`.
5. `strict_physical_wronskian.md`, blob
   `34f54280596bfc1cf3ee0f00cae5a18413ee9939`.
6. `full_ward_defect_adjoint.md`, blob
   `fe4608211f6a5f446ec334451e326bb1cb7d63e3`.

PR 214's linked-mark line is not an input. The original ledger,
criteria, prior packets and PR 166 work are unchanged.
