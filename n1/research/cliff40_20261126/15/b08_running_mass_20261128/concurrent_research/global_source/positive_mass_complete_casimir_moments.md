# Complete physical Casimir moments at nonnegative original mass

27 November 2026, America/Los_Angeles; 28 November 2026 UTC.
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/independent_science`. Issue 149, task `cliff40-15`, PR 166.
Input: `1f014a7797c1b7c8b9208652b4343c710bf8ae8f`.
Output scope: `n1/research/cliff40_20261126/15/b08_tuning_refinement_20261128/physical/`.

This actual-model theorem proves all positive integer Casimir moments,
a stronger centered kinetic mark, and a complete absolute response
bound on the nonnegative part of the original mass cap. The first
missing B08.3 supplier remains the relative interacting endpoint
comparison, followed by admissibility of the original crossing.
No milestone or score change is asserted.

The author supplied the kinetic coupling comparison, all-label Bessel
inequalities, moment estimate and complete response application.
Coordinating `/root` requested the separate positive-mass theorem and
checked the distinction between vacuum positivity and marked minors.
Distinct review is recorded separately. All work and review are
internal AI work, not external human or formal proof-system review.

## 1. Original physical statement

Use the original full physical transfer, state, one-bond Casimir and
character coefficients of [the input response theorem][response]:

\[
\begin{gathered}
3\mid N,\quad N\ge36,\quad t=N/3,\quad \beta=4/g^2\ge4,
\quad 0\le m\le1/2592,\\
T=K^{1/2}vF_m^{\rm can}K^{1/2},\qquad
\rho=T^N/Z_m,\qquad
\lambda_l(\beta)=\frac{2e^{-\beta}I_{l+1}(\beta)}\beta.
\end{gathered}
\tag{1}
\]

For each original spatial bond the Casimir has eigenvalue
`l(l+2)/4` for every label `l=0,1,2,...`. A label inside `Tr rho`
below means the complete functional calculus of that bond's Casimir.
All labels, compact links, Majorana variables, spinor outputs,
physical gauge constraint, periodic spatial boundary conditions and
antiperiodic temporal boundary conditions remain.

The new complete exponential moment and all integer moments are

\[
\boxed{
\operatorname{Tr}_{\rm physical}\rho
 \exp\!\left[\frac{l(l+2)}{4\beta+8l+4}\right]
\le2\sqrt2<3,}
\tag{2}
\]

\[
\boxed{
\operatorname{Tr}_{\rm physical}\rho
 (I+4\,\mathrm{Casimir})^{p/2}
\le3(9p\sqrt\beta)^p,
\qquad p=1,2,3,\ldots.}
\tag{3}
\]

Since `Z_abs=Z_m` at nonnegative mass, the inherited quantity `b`
equals beta. Equation (3) improves the old bound `3(5p beta)^p`
at every positive integer order for `beta>=4`, where
`9 sqrt(beta)<5 beta`. Marked Pfaffian coefficients are not assumed
nonnegative. For the original six readouts the complete consequence is

\[
\boxed{
\max_{i=1,2}\{
 |\partial_\beta c_i|,|\partial_\beta s_i|,
 |\partial_\beta\tau_i|\}
\le2^{28}N^7\left(13+\frac{843696}{\beta}\right).}
\tag{4}
\]

Derivatives fix the original mass. All spatial, temporal-current and
normalization marks remain. Section 6 includes the complete cubic
defect. This is an absolute estimate and gives no relative endpoint
bound at the size of `c_2`.

## 2. Exact complete physical comparison

For a fixed compact gauge field, the original Wilson operator has
Hermitian part `m I` plus the nonnegative Wilson Laplacian. At `m>0`
it is invertible. The original Majorana Pfaffian is real; its sign
cannot change when mass is increased to a large positive value,
where the prescribed Berezin orientation gives a positive leading
coefficient. Thus the vacuum Pfaffian is positive at `m>0` and
nonnegative at zero by continuity. The physical partition is positive.
This is exactly [the positive-mass contact proof, section 1][positive].
In particular `Z_abs=Z_m` on (1).

Consider on one bond the positive complete multiplier

\[
\frac{\lambda_l(2\beta)}{\lambda_l(\beta)},
\qquad l=0,1,2,\ldots.
\tag{5}
\]

Apply the Schatten Holder replication of [the input response theorem,
section 1][response] with (5) in place of its polynomial multiplier.
It gives

\[
\left[\operatorname{Tr}_{\rm physical}\rho
        \frac{\lambda_l(2\beta)}{\lambda_l(\beta)}\right]^N
\le
\frac{\text{complete partition with that temporal column's
gauge coupling doubled}}{Z_m}
\le1.
\tag{6}
\]

The temporal column consists of that bond's temporal plaquette on
each of the N slabs. The square root of (5) multiplied by the old
kinetic half has the exact complete eigenvalues
`sqrt(lambda_l(2 beta))`. It is the original Wilson kinetic half at
coupling `2 beta` on that bond; all other bonds and `v F_m^{can}`
remain unchanged. The resulting complete character series has
factorial decay, so this half factor is Hilbert--Schmidt.

For completeness, placing the square root of (5) outside `T` gives
a positive trace-class operator. Its nonzero eigenvalues agree with
those of the positive form obtained by placing (5) between the two
`T^(1/2)` factors. Holder with the remaining `T^(N-1)` gives the
Nth root of the replicated trace times `Z_m^((N-1)/N)`. Division by
`Z_m` proves the first inequality in (6). The explicit weighted
half-factor identity establishes these forms on the full space;
no finite representation selection is used.

Composing all N factors restores the entire original compact gauge
integral and its vacuum Majorana Pfaffian. Only the additional scalar
factor in that comparison integral is present:

\[
\exp\!\left[-\beta\sum_{\text{plaquettes in the column}}
        \left(1-\frac{\operatorname{tr}_{\bf2}U_p}{2}\right)\right]
\le1.
\tag{7}
\]

Vacuum positivity proves the last inequality in (6). The statement
is an estimate in the unchanged original state `rho`. The full
physical gauge condition, temporal holonomy and fermion coefficients
are retained. No source-marked law is declared positive.

## 3. All-label Bessel inequalities

For every integer `j>=0`, the positive series

\[
I_j(\beta)=\sum_{k=0}^{\infty}
 \frac{(\beta/2)^{j+2k}}{k!(j+k)!}
\tag{8}
\]

gives the exact equation

\[
\left(\frac{I_{j+1}}{I_j}\right)'
=1-\frac{2j+1}{\beta}\frac{I_{j+1}}{I_j}
 -\left(\frac{I_{j+1}}{I_j}\right)^2.
\tag{9}
\]

For every positive beta and all such integers,

\[
\boxed{
\frac{\beta}{j+\tfrac12+
                   \sqrt{\beta^2+(j+\tfrac32)^2}}
<\frac{I_{j+1}(\beta)}{I_j(\beta)}
<\frac{\beta}{j+\tfrac12+
                   \sqrt{\beta^2+(j+\tfrac12)^2}}.}
\tag{10}
\]

For the upper expression the right side of (9) is zero and its
derivative is positive. Its initial slope `1/(2j+1)` exceeds the
quotient's initial slope `1/(2j+2)`. First crossing from below is
therefore impossible. For the lower expression, its derivative and
the right side of (9) are respectively

\[
\frac{j+\tfrac12+
   (j+\tfrac32)^2/\sqrt{\beta^2+(j+\tfrac32)^2}}
 {[j+\tfrac12+\sqrt{\beta^2+(j+\tfrac32)^2}]^2},
\qquad
\frac{2j+2}
 {[j+\tfrac12+\sqrt{\beta^2+(j+\tfrac32)^2}]^2}.
\tag{11}
\]

The first is strictly smaller. The exact initial difference is

\[
\lim_{\beta\downarrow0}\frac1{\beta^3}
\left[
\frac{I_{j+1}(\beta)}{I_j(\beta)}-
\frac{\beta}{j+\tfrac12+\sqrt{\beta^2+(j+\tfrac32)^2}}
\right]
=\frac1{16(j+1)^2(j+\tfrac32)(j+2)}>0.
\tag{12}
\]

The other first-crossing argument proves the lower bound in (10).

For `j>=1`, apply the lower comparison at `2 beta` and the upper
comparison at beta. Because `(j+3/2)^2<=4(j+1/2)^2`,

\[
\begin{aligned}
\frac{I_{j+1}(2\beta)/I_j(2\beta)}
     {I_{j+1}(\beta)/I_j(\beta)}
&\ge
\frac{2[j+\tfrac12+\sqrt{\beta^2+(j+\tfrac12)^2}]}
 {j+\tfrac12+\sqrt{4\beta^2+(j+\tfrac32)^2}}\\
&\ge1+
\frac{j+\tfrac12}
 {j+\tfrac12+2\sqrt{\beta^2+(j+\tfrac12)^2}}.
\end{aligned}
\tag{13}
\]

Using `log(1+x)>=x/(1+x)` and
`sqrt(beta^2+(j+1/2)^2)<=beta+j+1/2` gives

\[
\log\frac{I_{j+1}(2\beta)/I_j(2\beta)}
              {I_{j+1}(\beta)/I_j(\beta)}
\ge\frac{j+\tfrac12}
 {2[j+\tfrac12+\sqrt{\beta^2+(j+\tfrac12)^2}]}
\ge\frac{j+\tfrac12}{2\beta+4j+2}.
\tag{14}
\]

Multiply the complete telescoping product from `j=1` to `j=l`.
Each denominator is at most `2 beta+4l+2`, and the exact numerator
sum is `l(l+2)/2`. Therefore

\[
\boxed{
\log\frac{I_{l+1}(2\beta)/I_1(2\beta)}
              {I_{l+1}(\beta)/I_1(\beta)}
\ge\frac{l(l+2)}{4\beta+8l+4},
\qquad l=0,1,2,\ldots.}
\tag{15}
\]

For `l=0` this is exactly zero. The scalar trivial-character factor
satisfies

\[
\partial_\beta\log\lambda_0=\frac{I_2}{I_1}-1.
\tag{16}
\]

For `beta>3/2`, the expression `1-3/(2 beta)` is a strict
subsolution of (9) with `j=1`: its derivative is `3/(2 beta^2)`
and the right side there is `9/(4 beta^2)`. At `beta=3/2` it is
zero and the Bessel quotient is positive. Below that beta it is
nonpositive. The upper bound in (10) also gives `I_2/I_1<1`. Hence

\[
-\frac3{2\beta}<\partial_\beta\log\lambda_0<0,
\qquad
1<\frac{\lambda_0(\beta)}{\lambda_0(2\beta)}<2\sqrt2.
\tag{17}
\]

The second line is the exact integral over `[beta,2 beta]`.
Combining (6), (15) and (17) proves

\[
\begin{aligned}
\operatorname{Tr}\rho
 \exp\!\left[\frac{l(l+2)}{4\beta+8l+4}\right]
&\le\frac{\lambda_0(\beta)}{\lambda_0(2\beta)}
       \operatorname{Tr}\rho
         \frac{\lambda_l(2\beta)}{\lambda_l(\beta)}\\
&\le\frac{\lambda_0(\beta)}{\lambda_0(2\beta)}<2\sqrt2.
\end{aligned}
\tag{18}
\]

This is the complete interacting moment (2).

## 4. Every positive integer moment

For every integer `p>=1`, beta at least four and every original label,

\[
(l+1)^p
 \exp\!\left[-\frac{l(l+2)}{4\beta+8l+4}\right]
\le(9p\sqrt\beta)^p.
\tag{19}
\]

For `0<=l<=beta`, the denominator is at most `13 beta`.
The exact Gaussian maximum on the full nonnegative real line gives

\[
\begin{aligned}
(l+1)^p e^{-l(l+2)/(4\beta+8l+4)}
&\le e^{1/(13\beta)}
       \left(\frac{13p\beta}{2e}\right)^{p/2}\\
&\le2(13p\beta)^{p/2}
\le(9p\sqrt\beta)^p.
\end{aligned}
\tag{20}
\]

The final inequality uses `2<=2^p`, `52<=81` and `sqrt(p)<=p`.
For `l>=beta>=4`, the denominator is at most `13l` and
`l+1<=5l/4`. The exponential maximum gives

\[
\begin{aligned}
(l+1)^p e^{-l(l+2)/(4\beta+8l+4)}
&\le\left(\frac54\right)^p
       \left(\frac{13p}{e}\right)^p\\
&\le\left(\frac{65p}4\right)^p
\le(9p\sqrt\beta)^p,
\end{aligned}
\tag{21}
\]

because `65/4<18<=9 sqrt(beta)`. These ranges cover all labels;
neither is removed from the trace. Multiplying (19) by the exponential
in (2) and taking the complete physical trace proves (3).

## 5. Original electric derivative and centered kinetic mark

The original contracted derivative `J` and its adjoint, defined in
[the input response theorem, equation (10)][response], have full
norm at most `3(l_e+l_b)/2` on every pair of bond labels. The
complete joint-Casimir argument used there and (3) give

\[
\max\{\operatorname{Tr}\rho|J|^p,
          \operatorname{Tr}\rho|J^\dagger|^p\}
\le3^{p+1}(9p\sqrt\beta)^p,
\tag{22}
\]

\[
\max\{\|J\|_{\rho,16},\|J^\dagger\|_{\rho,16}\}
\le864\sqrt\beta.
\tag{23}
\]

The positive-moment notation is that of the input theorem. The full
temporal primitive still has its density commutator and both incident
bond derivatives. Equation (23) alone does not give a decaying bound
for that entire primitive.

The separately proved [centered complete response theorem][centered]
establishes at every original label

\[
0\le\partial_\beta\log\frac{\lambda_l}{\lambda_0}
\le\frac{217}{256\beta^2}l(l+2).
\tag{24}
\]

Equation (3) at `p=32`, together with `l(l+2)<=(l+1)^2` and
`3^(1/16)<2`, bounds the half-kinetic score's sixteenth moment on
each bond by

\[
\frac{217}{512\beta^2}
       [3(288\sqrt\beta)^{32}]^{1/16}
\le\frac{217\cdot288^2}{256\beta}
=\frac{70308}{\beta}.
\tag{25}
\]

The scalar triangle inequality in the full positive joint measure
of all `3N^3` commuting Casimirs therefore proves

\[
\boxed{
\left\|\frac12\partial_\beta\log
             \frac{K}{\lambda_0^{3N^3}}\right\|_{\rho,16}
\le\frac{210924N^3}{\beta}.}
\tag{26}
\]

The scalar cancellation and all two-step and four-step source slab
counts are those of [the centered theorem, section 4][centered].
The state and every original normalized readout remain unchanged.

## 6. Complete current, defect and determinant response

The inherited full local pair budget is `2^28`, because `b=beta`.
All kinetic halves, spatial multiplications, source density
commutators, explicit electric `1/beta` derivatives and partition
derivatives have the total price proved in [the centered theorem,
section 5][centered]. Substitution of (26) gives

\[
\begin{aligned}
&\left[4N
 \left\|\frac12\partial_\beta\log
                \frac{K}{\lambda_0^{3N^3}}\right\|_{\rho,16}
              +13N^4\right]2^{28}N^3\\
&\qquad\le2^{28}N^7
       \left(13+\frac{843696}{\beta}\right).
\end{aligned}
\tag{27}
\]

The final `N^3` is the unchanged summed sink. Both centered-difference
coefficients have total absolute value one. All original spinor
contributions and all six readouts are included, proving (4).
The spatial and source-density marks remain in the constant term.
For beta at least four this strictly improves the earlier bound
`2^46 N^7`, since

\[
13+\frac{843696}{\beta}
\le210937<262144=2^{18}.
\tag{28}
\]

The integrated four-step Ward identity retains every linear and
cubic source and gives `b_i=-s_i-mc_i`. Differentiating it at fixed
mass includes the original cubic coefficient derivative
`partial_beta(1/beta)=-1/beta^2` and all other marks. Thus

\[
\boxed{
|\partial_\beta b_i|
\le\frac{2593}{2592}\,2^{28}N^7
                \left(13+\frac{843696}{\beta}\right).}
\tag{29}
\]

The unchanged value bound is `2^28 N^3`. Each derivative of either
original quadratic determinant has four products. For the defect
determinant use exactly
`c_1 b_2-c_2 b_1=-(c_1 s_2-c_2 s_1)`. Consequently

\[
\boxed{\begin{aligned}
|\partial_\beta(c_1\tau_2-c_2\tau_1)|,
\quad
\left|\partial_\beta\frac{P}{Z_N^2}\right|,
\quad
|\partial_\beta(c_1b_2-c_2b_1)|
\le2^{58}N^{10}\left(13+\frac{843696}{\beta}\right).
\end{aligned}}
\tag{30}
\]

Products are independent complete original integrations. The only
pointwise Pfaffian positivity step was the vacuum comparison (6)–(7).
This section uses the original physical trace inequalities and full
marked-source placement, not positivity of marked spacetime minors.

## 7. Prescribed running coupling and the remaining relative gap

At the positive original endpoint `m=1/2592`, and throughout the
nonnegative cap, the prescribed coupling with fixed `K_0>0` and
`log N>=K_0` gives the actual finite inequalities

\[
\begin{gathered}
\beta_N=\frac{4\log N}{K_0},\\
\operatorname{Tr}\rho(I+4\,\mathrm{Casimir})^{p/2}
\le3\left(18p\sqrt{\frac{\log N}{K_0}}\right)^p,\\
\left\|\frac12\partial_\beta\log
             \frac{K}{\lambda_0^{3N^3}}\right\|_{\rho,16}
\le\frac{52731K_0N^3}{\log N},\\
\max_i\{|\partial_\beta c_i|,|\partial_\beta s_i|,
                           |\partial_\beta\tau_i|\}
\le2^{28}N^7\left(13+\frac{210924K_0}{\log N}\right).
\end{gathered}
\tag{31}
\]

No ordered zero-coupling limit is substituted. The vacuum proof does
not extend to negative mass, where its Pfaffian sign step is unavailable.
Physical faithfulness gives `c_2>0`; the original Gram gives
`|c_1|<=c_2`. Complete differentiation yields only

\[
\left|\partial_\beta\frac{c_1}{c_2}\right|
\le\frac{2^{29}N^7}{c_2}
       \left(13+\frac{843696}{\beta}\right).
\tag{32}
\]

The other four endpoint ratios retain the actual `c_2` denominator
and its derivative, as in the centered theorem. The needed signal
size and relative connected cancellation have not been proved.
The five `1/32` comparisons and an admissible original numerator
crossing remain open. These complete moment and absolute-response
improvements therefore carry no automatic B08.3 credit, including
under a smaller accounting subdivision.

## 8. Verification and provenance

The adjacent exact verifier checks the arbitrary-order recurrence,
both Riccati comparisons and initial coefficients, all doubling and
telescoping constants, the positive Holder exponent, moment bounds,
complete source-budget constants and running-coupling substitutions.
Finite rational interval checks of the complete Bessel series retain
an explicit infinite-tail bound. They accompany the analytic
full-state argument; they do not evaluate the physical integral or
prove an interacting relative signal estimate.

The separate registry pins the imported physical proofs to the input
and records the exact hash of the newly authored centered-response
dependency. Its distinct internal AI review is separately available.
Provenance checks and reviewer replays are excluded from the primary
scientific check count.

The primary verifier passes eight grouped scientific checks containing
130 exact internal assertions. These are eight checks, not 130 extra
scientific checks. A separate provenance group checks seven input
files and the one newly authored dependency. The analytic scope and
remaining relative endpoint gap are unchanged by those finite checks.

[response]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1f014a7797c1b7c8b9208652b4343c710bf8ae8f/n1/research/cliff40_20261126/15/b08_running_domain/response/polynomial_full_current_response.md
[positive]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1f014a7797c1b7c8b9208652b4343c710bf8ae8f/n1/research/stage35_20261124/currents/positive_mass_contact.md
[centered]: centered_complete_physical_beta_response.md
