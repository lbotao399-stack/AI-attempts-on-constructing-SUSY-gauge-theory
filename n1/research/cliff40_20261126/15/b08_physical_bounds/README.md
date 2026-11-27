# B08: interacting time, source-mass, and full-kernel bounds

27 November 2026, Asia/Shanghai. Human operator: Li Botao.  
Actual AI system: ChatGPT, GPT-6 Astra Pro. Integrator: `/root`.  
Scientific parent: `74550a0e38db543b07de0ee34fc4efd85aec0222`, open PR166.  
Task: Issue149 / `cliff40-15`, continuing original B08 under Issues104 and15.  
Criterion: `b1ad828db63243a62941cc7416fe970710ffc654`.

**Three bounded analytic results are supplied. Original B08 remains open;
the accepted Wilson score remains 40.** The original Wilson gauge action,
complete adjoint Majorana field, source normalization, thermal boundary
conditions, and signed mass cap are retained. The complete interacting
mass-renormalization trajectory has not been constructed.

## 1. Actual interacting divergence: a macroscopic time gain

The [time-smoothing proof](force/interacting_time_smoothing.md) uses the
complete positive physical transfer and original source adjoints. For
`3|N`, `N>=18`, `|m|<=1/2592`, and positive gauge coupling parameter,
the original spinor readout `ell_2` and physical two-point function
`G` satisfy

\[
\boxed{
0\le
\ell_2\mathcal G^{\partial_0^cS_0,\partial_0^cS_0}(N/3)
\le\frac{49}{N^2}
\left[-\ell_2\mathcal G^{S_0,S_0}
\left(N/3-\lfloor N/6\rfloor\right)\right].}
\]

If `6|N`, the coefficient is **36**, and the last time is exactly
`N/6`. The proof retains the stronger positive second difference at
the three macroscopic times before using this one-term bound. It
keeps both thermal orientations and the entire physical spectrum.
Every shifted strip remains in the original contact-free domain.

In the physical determinant estimate, the connected subtraction
`-s_2^2` remains. The exact integrated Ward identity gives

\[
2(c_1\tau_2-c_2\tau_1)
=c_1\partial_0^cc_1-c_2\partial_0^cc_2+c_1b_2-c_2b_1.
\]

The proof bounds the last term using the complete Gram minor, including
the full cubic defect, its cross terms and six-fermion contribution.
It introduces no physical excitation gap. The common partition cancels
when this homogeneous fourth-degree estimate is expressed in raw
two-point amplitudes.

**What is still needed:** a quantitative bound on the earlier unmarked
supercurrent selfcorrelation and a sufficiently small relative constant
against the physical Wronskian. The power gain alone supplies neither
the determinant margin nor its parameter derivatives.

## 2. Complete source maps: both mass derivatives

The [mass proof](mass/polar_source_mass_derivatives.md) differentiates
the entire positive one-particle conjugation matrix already denoted by
`S` in the parent source theorem. Its inverse square root represents
the exact half-density conjugation. Thus the calculation includes the
first and second derivatives of the polar factor.

For mass-independent original Majorana coefficient rows `f_j`, degree `r`, and
density-centered source map denoted by a hat in the parent theorem,

\[
\begin{aligned}
\left\|\partial_m
\widehat{(f_1\lambda)\cdots(f_r\lambda)}\right\|
&\le6r\left(\frac{72}{\sqrt{2591}}\right)^r
\prod_{j=1}^{r}\|f_j\|_2,\\
\left\|\partial_m^2
\widehat{(f_1\lambda)\cdots(f_r\lambda)}\right\|
&\le[11r+29r(r-1)]
\left(\frac{72}{\sqrt{2591}}\right)^r
\prod_{j=1}^{r}\|f_j\|_2.
\end{aligned}
\]

These bounds hold on the complete signed cap, at arbitrary compact gauge
links, without a spatial-volume factor. The same constants hold for
every static mass-profile direction of supremum norm at most one,
with the mass profile itself inside the full signed profile cap.
Every coherent choice, creator-order sign, coincident contact and source
degree remains. There is no estimate using the minimum eigenvalue of
the extensive Fock density.

| Original source factor | First explicit source derivative | Second explicit source derivative |
|---|---:|---:|
| Linear current | 6 times its full row majorant | 11 times its full row majorant |
| Complete cubic defect term | 18 times its full row majorant | 207 times its full row majorant |

The original curvature, covariant differences, spinor/color coefficients
and `g^2/4` factor multiply these prices. Differentiating a full physical
strip also differentiates its density and propagation factors. The
displayed prices concern the explicit source maps; the connected
thermal mass insertion remains to be estimated.

## 3. Original eighty-one-path kernel at the physical displacement scale

The [kernel proof](transport/physical_scale_kernel_comparison.md) uses
the exact normalized compact kernel and every original path. For
`beta=4/g^2`, `0<g<=1/2`, the specified input change is

\[
U'_\ell=\exp\!\left(\frac{ig}{2}A_\ell\mathbin\cdot\sigma\right)U_\ell.
\]

The proof defines `L_e` as the mean over all eighty-one paths of the
sum of the norms of their link increments, counting every traversal.
The required real intake is `||M_e(U)||>=1/2` on affected bonds and
`L_e<=1/2`. For these inputs,

\[
\boxed{
\mathbb E_{K_\beta(\cdot\mid U)}
\left[\frac{K_\beta(\bar U\mid U')}{K_\beta(\bar U\mid U)}\right]^2
\le\exp\!\left(4\sum_eL_e^2\right)
\le\exp\!\left(\frac{6380}{27}\sum_\ell|A_\ell|^2\right).}
\]

The exact path row and column constants are `11` and `145/27`.
The estimate has no exponential price in `beta`; its exponent still
depends on the complete squared fine displacement and may grow with
the number of changed links. It covers the entire normalized Haar law.

The comparison acts on the norm of the **complete** signed
Grassmann/source function inside its squared integral. Equation (23)
retains the whole change of the fine action and source factor. The
normalized mixed coupling score retains its covariance contact and
all product cross marks. At fixed inputs its coefficient is
`(1+sqrt(6))/beta`; the stated moving-input family with fixed `U,A`
adds `1/(2 beta)`. Further input and source derivatives remain explicit.

For identical later normalized gauge kernels, the full-history
likelihood ratio is exactly its first-step ratio. Its second moment
does not grow with blocking depth. Both independent coarse copies
remain, and their likelihood second moments multiply. Genuinely
different later kernels require the separately stated uniform
conditional intake; that intake is not proved on the physical
trajectory here.

This theorem does not bound the changing physical fine factor at the
current signal scale or cover the complementary fine-field domain.
After complete saturation at fixed original fields, the parent already
proves exact auxiliary-kernel cancellation. The new estimate applies
before that cancellation or to actual changing-input comparisons.

## 4. A preserved failed inference

The time proof includes an exact noncommuting transfer example with
`0<=T'<=T` but

\[
\operatorname{Tr}(T^{10}AT^4A)=\frac{8193}{1048576},
\qquad
\left.\frac{d}{du}\operatorname{Tr}
[(T+uT')^{10}A(T+uT')^4A]\right|_{u=0}
=-\frac{2739529}{1048576}.
\]

The derivative magnitude exceeds fourteen times the positive trace.
The entire four-state embedding has an odd source and doubles both
values. This disproves the proposed abstract inference from a local
positive relative transfer mark to a relative marked-current bound;
it is not a Wilson counterexample. In particular, neither the mass
source result nor a pointwise real-mass upper bound may be differentiated
into the missing connected-response estimate.

## 5. Proof, finite checks, and distinct review

All component imports have exact parent commit, repository path,
Git blob and SHA256 identities. The component certificates distinguish
finite algebra from arbitrary-volume analytic arguments.

| Component author | Distinct analytic review | Root frozen replay |
|---|---|---|
| `/root/b08_force_signal` | `/root` and [mass author](mass/reviews/force_review.md) | 124 named exact assertions |
| `/root/b08_connected_mass` | `/root` and [force author](force/reviews/mass_review.md) | 25,013 declared checks |
| `/root/b08_transport_closure` | `/root` and [force author](force/reviews/transport_review.md) | 71,720 declared checks |

All are separately tasked **internal AI** reviews. They are not
external human refereeing or formal proof-assistant verification.
The [root scope decision](INTEGRATION_REVIEW.md) records which
acceptance conditions remain unsupplied. Each component's root review
has a receipt identifying the exact finalized proof, verifier,
certificate and imported sources.

Run from this directory:

```sh
python3 -I -B reproduce.py
```

The program checks the frozen manifest and source/review identities,
then runs each of the three existing verifiers in `--check` mode and
confirms that no recorded file changed. The mass component requires
NumPy and SymPy. It checks full 64-state differentiated polar identities
over the rationals, and all 4,096 coherent coefficients at derivative
orders zero, one and two over both declared finite fields. Those
finite-field tests are not claimed as rational proofs of every such
coefficient. The force and transport finite fixtures likewise do not
replace their written interacting and Haar arguments.

## 6. Exact continuation target

At the original macroscopic times, prove the actual interacting
unmarked current size and a small relative defect bound, followed by
the full connected mass and coupling responses in the same raw
determinant norm. Match the additive Wilson mass, prove physical
endpoint signs and the required determinant margin, and keep the
tuned trajectory in its admitted source and locality domain.

Fixed-bare RC and fixed-output RC-prime remain distinct. The common
physical partition still cancels; no new physical partition floor,
physical mass gap, exponential clustering assumption, or mandatory
full-C15 prerequisite is introduced. Original-native and native-corner
claims are unchanged.

The milestone evidence, remaining estimate and next action are recorded
in this bounded packet, the signed discussion append, and PR166. This
submission requests no milestone acceptance or score change and keeps
the canonical milestone and coordination records unchanged.
