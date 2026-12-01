# November pressure and complete-source transfer: exact remaining obligations

2026-12-01. Human operator: Li Botao. AI source audit:
ChatGPT, GPT-6 Astra Pro, `/root/qcd_transfer`.
Project input: `319c61e2a96ad8d6fbdb3a1094bd0a02709e8b46`.
Donor input: `yang-mills-group/OpenAI-QCD-20261104` at
`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`.

This is an audited source-transfer assessment, not a new construction or a
completed C14/C18 theorem. No donor build was run. The full original
Wilson–Majorana fields, signed denominator, temporal seam and source
radii remain fixed throughout the assessment.

## 1. Two proposed gains are already in the project

The full physical-transfer mass comparison already proves

\[
 Z_m\ge (1+m)^{6V}Z_{\rm gauge},\qquad m>-1,
 \qquad
 0\le\partial_m\log Z_m\le\frac{6V}{1+m}.
\]

The source is [the original mass-normalization theorem][original-pressure],
equations (4)–(8). It applies to every positive temporal extent admitted
by the original transfer. The proof compares the entire Fock densities,
then takes the leading coefficient of the complete large-mass polynomial.
The independent saturation proof in `majorana_bare_pressure.md` reproduces
the first bound for even temporal extent and supplies no stronger estimate.

The project also already proves the all-degree physical local-mass source
bound [in the original signed law][original-source], equations (13)–(14):

\[
 \left|\left[\prod_y\delta_y^{k_y}\right]
                 \frac{Z(m+\delta)}{Z(m)}\right|
 \le\prod_y\binom6{k_y}(1+m)^{-k_y},
 \qquad 0\le k_y\le6,
\]
\[
 \sum_{(k_y)}\left(\prod_y r_y^{k_y}\right)
 \left|\left[\prod_y\delta_y^{k_y}\right]
                 \frac{Z(m+\delta)}{Z(m)}\right|
 \le\prod_y\left(1+\frac{r_y}{1+m}\right)^6.
\]

The symbols in these displays are the original source's mass shifts,
coefficient orders and source radii. All twelve fields at one site occur at
order six. Arbitrary time separations and coincident contacts are already
covered. Its Section 5 also treats the inherited mixed fermionic sources.
Thus importing the donor's complete minors or scalar saturation does not
by itself add a missing C14 estimate.

## 2. What the donor's pressure selector actually assumes

[Massive/Pressure/Runs.lean][runs], lines 87–94, defines `Ray.Budget`.
The file's own `Z`, `Y`, `U`, `L` denote the actual partition at a chosen
stop, its accumulated analytic scalar, a positive upper cost, and a
positive relative lower budget. The hypotheses are exactly:

\[
 Y_i(z)\ne0,
 \qquad
 \left|\frac{Z_i(z)}{Y_i(z)}\right|\le U_i
 \quad\hbox{on the stated closed complex disk},
\]
\[
 U_iL_i\le\left|\frac{Z_i(0)}{Y_i(0)}\right|.
\]

The analytic family is one original bare-mass ray. Exact conservation
relates its partition functions at all stops. Lines 122–135 then prove
that one common real parameter in the interval \([1/2,1]\) satisfies

\[
 U_iL_i^{21}
 \le\left|\frac{Z_i(x)}{Y_i(x)}\right|\le U_i
\]

at every stop in the selected set. The exponent is exactly 21. There is
no extra product over the number of stops in this displayed bound.

The two analytic pressure budgets are hypotheses. The header explicitly
says they are not supplied by this module. The selector also does not
choose a prescribed Ward root. For one gluino, importing the selector
without a joint mass-tuning argument would change the scalar soft-mass
coordinate being constructed. The project needs the bound on the same
history whose mass satisfies its original supersymmetric Ward condition.

## 3. The donor route relevant to complete local source bounds

The applicable source chain is explicit:

| Pinned module | Actual mathematical content |
| --- | --- |
| [Massive/Reservoir/Bare.lean][bare], lines 29, 49 | `signed`, `base_health`: adapted-link reflection for the original bounded Borel Grassmann tests and the original density. |
| [Massive/Reservoir/Pixels.lean][pixels], lines 46, 68, 74 | `visible_ratio`, `active_step`, `state_health`: exact normalized source ratio, exact next step, and reflection property at every scale. |
| [Massive/Reservoir/Norm.lean][norm], lines 15–25 | `Bank.planetary`: an integrated norm budget for the full normalized Grassmann density gives a local-source bound. |
| [QCD/Plum/Fable.lean][fable], line 30 | The exact source-support cost `quota`. |

The donor's `X` is its complete normalized Grassmann density. The
`Stated` hypothesis in `Norm.lean` is an integral of its coefficient norm
over the original compact gauge Haar measure. It is not the absolute
value of its signed partition. The theorem additionally assumes
`Healing J X`, continuity, `Cvol X=1`, an even period of at least four,
and the specified support margin.

With the donor's original `A`, `r`, `J`, and `w`, its conclusion is

\[
 \left|\operatorname{Tide.fresh}Xx\right|
 \le
 \exp\!\left(|A|[2(r+2\operatorname{longM}J)]^4\right)w,
 \qquad
 \operatorname{longM}J=40(J.J+3).
\]

At the donor's chosen `J.J=4`, this cost is exactly

\[
 \exp\!\left(|A|(2r+1120)^4\right)w.
\]

It depends on the retained local support and pressure budget, with no
ambient-volume factor in that conclusion. The proof uses reflection
doubling in all four directions. It retains the whole coefficient
algebra, including odd tests, and does not require a nonnegative gauge
marginal. These features make it a more pertinent candidate for the
missing complete source norm than another bare-pressure lower bound.

The transfer obligations for the present theory are nevertheless real:

1. Prove the corresponding full normalized-density norm budget for the
   actual generated one-adjoint-Majorana densities and accumulated scalar.
2. Prove the exact reflection/source transformation through the actual
   gauge and Majorana kernels, with the original temporal antiperiodic
   and spatial periodic boundary conditions. The temporal B02 theorem
   alone does not supply the all-direction `Healing` assumption.
3. Verify the source support, coefficient radius, and all contact terms
   after the full sequence of actual blocking operations. The original
   local-mass theorem explicitly excludes arbitrary joint spacetime gauge
   spectators and fixed coarse-gauge conditional norms.
4. Supply these estimates on the tuned gluino-mass history, rather than
   on a separately selected mass ray.

The donor's [Reservoir/Pilot.lean][pilot], lines 19–22, also distinguishes
its cylinder hierarchy from the subsequent field limit and physical
mass/current reconstruction. Its final `hierarchies` theorem at line 142
specializes to six flavors. A generic parameter in an intermediate
module does not supply the one-adjoint-Majorana existence specialization.

## 4. Exact size of the existing endpoint acceptance budget

[Terminal normalization][terminal], equations (38)–(40), already gives a
fully nonlinear, signed endpoint theorem. Its missing input is the actual
generated soul at the original radius, not a new proof of its algebraic
majorant. For the smallest admitted terminal side, \(L_p=4\),

\[
 V=4^4=256,\qquad 6V=1536,
\]
\[
 \sup_U\sum_I|W_I(U)|
       \left(\frac{2592}{20737}\right)^{|I|/2}
 \le
 \log\!\left[1+\frac12
       \left(\frac{2591}{20737}\right)^{1536}\right].
\]

The threshold has the following exact upper bound:

\[
 8\cdot2591=20728<20737,
\]
\[
 \log\!\left[1+\frac12
       \left(\frac{2591}{20737}\right)^{1536}\right]
 <\frac12\left(\frac18\right)^{1536}
 =2^{-4609}.
\]

This calculates the restrictiveness of that sufficient global endpoint
class. It does not prove the class is empty, and does not prove that an
actual trajectory cannot enter it. No currently audited donor theorem
in this packet supplies this particular norm bound for the present
generated Majorana soul.

The original scalar extraction identity is also exact:

\[
 Z_{N,p}^{\rm canonical}=e^{v_{N,p}}\widehat Z_{N,p}.
\]

Consequently the inherited bare bound supplies only

\[
 \log\widehat Z_{N,p}
 \ge -v_{N,p}
 +6V_{\rm fine}\log(1+m)
 +\log Z_{{\rm gauge},{\rm fine}}.
\]

Here the subscript `fine` states which original volume and gauge integral
occur in the existing theorem. A cutoff-uniform conclusion needs the
actual cancellation with the prescribed accumulated scalar, or a new
coarse pressure budget. Exact conservation alone does not estimate that
cancellation. [Massive/RG/History.lean][history], lines 7–10 and 89–103,
makes the same separation between exact normalization and the analytic
trajectory/pressure obligations.

## 5. Bounded verification and status

The adjacent exact saturation verifier completed with `passed=true`.
It checks six noncommuting original compact backgrounds, complete
saturation, two independent mass-contact extractions, a singular original
thermal background, and four exact free thermal periods. Those checks
support the independent reproduction and its source signs. They do not
verify an all-scale pressure budget, an endpoint soul radius, or a Ward
root. C14, C15, C18, and the physical construction score remain unchanged.

[original-pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md
[original-source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/319c61e2a96ad8d6fbdb3a1094bd0a02709e8b46/n1/research/intrinsic_covariance_20261125/local_mass_sources.md
[terminal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/319c61e2a96ad8d6fbdb3a1094bd0a02709e8b46/n1/research/cliff40_20261126/18/terminal_normalization.md
[runs]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Pressure/Runs.lean
[bare]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Bare.lean
[pixels]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Pixels.lean
[norm]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean
[fable]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Plum/Fable.lean
[pilot]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Pilot.lean
[history]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/RG/History.lean
