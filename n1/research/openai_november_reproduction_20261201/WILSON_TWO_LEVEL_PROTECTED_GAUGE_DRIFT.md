# Same-history protected Wilson energy transfer: two-level signed contact and zero-safe lift

## Scope

The primary fixture is the actual SU(2) native clock-5/6 spectator pair on the frozen $N=36,m=-1/2$ outside roots, with prescribed $\beta_0=4\log36$. Physical AP source marks remain at clocks 0 and 11. The true unmarked two-leaf law, with all other links frozen, is $dW_\beta=Z_\beta^{-1}e^{\beta E(x,y)}\,dx\,dy$ on two Haar $S^3$ leaves, where $E=5x_0+5y_0+x\cdot y$. The signed $F_j,F_v$ are the original Wilson–Majorana cofactor rows and vacuum, with no modulus insertion into either physical numerator or denominator. Their absolute envelope $A=\sum_j|\lambda_j F_j|$, with vacuum included unless otherwise specified, is solely an estimation measure. Arbitrary $\beta\ge1$ means varying the Wilson action at the same fixed endpoint and same frozen exterior, not a claim about an interval of cutoff numbers or about tuned mass.

## 1. Exact additive contact on adjacent levels

Let nested sigma fields be $\mathcal G\subset\mathcal H$ in one Wilson history. Write $P_{\cal L}$ for true Wilson conditional expectation and $S=P_{\rm fine}[\partial_\theta\log w]$ for the unnormalized logarithmic score of a differentiable physical Wilson weight. For each original raw row $F$, with any explicit $\theta$ dependence kept, let $F_{\cal L}=P_{\cal L}F$, $S_{\cal L}=P_{\cal L}S$. Differentiating the normalized conditional law gives
\[
 \dot F_{\cal G}=P_{\cal G}\{\dot F_{\cal H}
                    +F_{\cal H}(S_{\cal H}-S_{\cal G})\}.
\]
Equivalently the energy can be attached to a raw vector and transferred linearly as the augmented pair $(F_{\cal L},T_{\cal L})=(P_{\cal L}F,P_{\cal L}[\partial_\theta F+SF])$. The transition from fine to coarse applies $P_{\cal G}$ to each component; $\dot F_{\cal L}=T_{\cal L}-F_{\cal L}S_{\cal L}$. This triangular composition telescopes over arbitrary nested levels. The distinction is that $\dot F$ itself transfers with a contact, whereas the marked pair transfers by conditional convolution, not by multiplying independent one-level laws.

For the signed vacuum $V=F_v$ and a numerator $U$, form only the final ratio $R_{\cal G}=U_{\cal G}/V_{\cal G}$ when $V_{\cal G}\ne0$. The additive identity retaining the physical denominator is
\[
V_{\cal G}\dot R_{\cal G}
=P_{\cal G}\{\dot U_{\cal H}-R_{\cal G}\dot V_{\cal H}\}
 +P_{\cal G}\{(U_{\cal H}-R_{\cal G}V_{\cal H})(S_{\cal H}-S_{\cal G})\}.
\]
It never divides by $V_{\cal H}$; a child cell may have signed cancellation or an exact zero. On cells where $R_{\cal H}$ exists, the first term can be written as $P_{\cal G}\{V_{\cal H}\dot R_{\cal H}+(R_{\cal H}-R_{\cal G})\dot V_{\cal H}\}$, but this form should not be used across child zeros. The second term is the between-level physical contact, not a known-zero estimator component. No product-of-means is replaced by a same-history product.

For the native pair take $\mathcal H=\sigma(y)$, $\mathcal G$ trivial, $S=E$. The tilted $x$ law has vector $5e_0+y$, $r(y)=\sqrt{26+10 y_0}\in[4,6]$. Its integral is $z(s)=2I_1(s)/s$ with $s=\beta r$ and standard modified Bessel functions. Thus the retained Wilson weight is $w_{\cal H}(y)=e^{5\beta y_0}z(\beta r)$ and its marked score is
\[
e_{\cal H}(y)= 5y_0+r(y)\frac{I_2(\beta r(y))}{I_1(\beta r(y))}.
\]
The within term has the actual conditional score $E-e_{\cal H}(y)$; the between term has $e_{\cal H}(y)-E_W E$. Neither signed term may be dropped.

## 2. Exact least-norm lift and smooth source-square lift of corrections

Write $A_{\cal H}=P_{\cal H}A$, $H=\sum_j(\lambda_j F_j)^2$, and $H_{\cal H}=P_{\cal H}H$. Assume total reference mass $a=E_W A>0$; formulas are assigned zero on null cells. The true estimator law is $d\nu=A\,dW/a$, with coarse marginal $d\nu_{\cal H}=A_{\cal H}\,dW_{\cal H}/a$. A coarse raw correction $q_{\cal H}$ can be lifted as $q=(A/A_{\cal H})q_{\cal H}$. Then $P_{\cal H}q=q_{\cal H}$ exactly and
\[
\|q/A\|_{L^2(\nu)}=\|q_{\cal H}/A_{\cal H}\|_{L^2(\nu_{\cal H})}.
\]
For every other raw lift $P_{\cal H}q=q_{\cal H}$, conditional Jensen for $q/A$ under $\nu$ gives the corresponding lower bound. This is the minimum second moment among lifts; no sign of $V_{\cal H}$ was used.

To keep smooth source zeros use $\kappa=H/H_{\cal H}$ and $q^{\rm sq}=\kappa q_{\cal H}$. This is another exact lift and
\[
E_W[(q^{\rm sq})^2/A\mid\mathcal H]
\le(q_{\cal H}^2/H_{\cal H}^2)\,E_W[H^{3/2}\mid\mathcal H]
\le C_D q_{\cal H}^2/A_{\cal H}.
\]
The first inequality is $H\le A^2$. For the second, the conditional tilted $S^3$ law of $x$ satisfies $E H^{3/2}\le C_D(EH)^{3/2}$ uniformly in $\beta\ge1$, all $y$, and all coefficients of fixed degree $D$ in $x$. Rotate to the tilt pole, choose a stereographic chart, scale its real coordinate by $\sqrt{\beta r}$, and clear its fixed power of $1+|u|^2/(4\beta r)$. The numerator functions are bounded-degree polynomials. A fixed scaled cube has density bounded below, giving a uniform lower bound on the squared polynomial norm in coefficients; the Gaussian-weighted enlarged chart gives the upper bound on the cubed norm. Off that chart the exponential suppression dominates the fixed polynomial scaling. The $\beta r$-bounded range is compact. Apply this to each squared source, and $A_{\cal H}\le\sqrt d\,\sqrt{H_{\cal H}}$ for $d$ included rows. This gives a chart-free comparison among estimator norms on the complete compact physical sphere, not a truncation of the physical law.

Whenever $P_{\cal H}\kappa=1$, the precise lifted derivative contact is
\[
 P_{\cal H}\dot\kappa=-P_{\cal H}[\kappa(S-S_{\cal H})],\qquad
 P_{\cal H}\{\partial_\theta(\kappa q_{\cal H})
        +\kappa q_{\cal H}(S-S_{\cal G})\}
    =\dot q_{\cal H}+q_{\cal H}(S_{\cal H}-S_{\cal G}).
\]
For the source-square lift, this is an ordinary derivative where $H_{\cal H}>0$ and the normalized identity elsewhere can be taken in weak raw-mean form at fixed support. First integrate each exact leafwise coarse Wilson Stein increment, then lift by this identity. Its net mean and full differentiated mean vanish. Fine leafwise Stein divergences are also zero after differentiating only when their within-cell score contact is kept. Thus both the protected contribution and every zero-integral estimator subtraction can be tracked on the same sampled history; omitting contacts would change the physical derivative.

## 3. Relative bound in the actual current envelope, and sharp necessity of signed conditioning

For this pair $|\beta(e_{\cal H}-E_W E)|$ and $|\beta(E-e_{\cal H})|$ have bounded fixed moments under $\nu$, uniformly for $\beta\ge1$ and arbitrary fixed-degree nonzero row coefficients. In the conditional $x$ tilt, the variable $u=1-\widehat v\cdot x$ has unnormalized density $e^{-s u}\sqrt{u(2-u)}$ on $[0,2]$. Its fixed moments are $O(s^{-k})$, by a lower denominator estimate on $[0,1/s]$ and an upper Gamma integral. In the retained law $z(\beta r)\asymp e^{\beta r}(1+\beta r)^{-3/2}$ and $11-(5t+r(t))\asymp1-t$ uniformly on $[-1,1]$. Thus $\beta(1-y_0)$ has bounded moments and $\beta|e_{\cal H}-(5y_0+r)|=O(1)$. For the change from $W$ to $\nu$, use Cauchy–Schwarz and the fixed-degree norm bound $E_W A^2\le C(E_W A)^2$ proven for the actual pair in the preceding packet. The projected score has the same bound under the true $\nu_{\cal H}$ by definition of marginal. In particular the raw normalized between contact for frozen rows satisfies
\[
|E_W[D_{\cal H}\,\beta(e_{\cal H}-E_W E)]|/a
 \le C_D\|D_{\cal H}/A_{\cal H}\|_{L^2(\nu_{\cal H})},\quad
D_{\cal H}=U_{\cal H}-R_{\cal G}V_{\cal H}.
\]
There is also an analogous within-block estimate with the true fine contrast. After dividing by $V_{\cal G}$ the inevitable conditioning factor is $a/|V_{\cal G}|$, not a bare-reference scale. If physical external integrations can make the signed mean arbitrarily small, the lift does not bound the final quotient independently of a conditioning estimate.

A sharp structural witness uses the actual coupled Wilson energy but test polynomials, not a claim about the physical Pfaffian. Fix $\beta_0$ and $\mu=E_{W_{\beta_0}}y_0$, and freeze $U(y)=\beta_0(y_0-\mu)$, $V(y)=\epsilon$ for $0<\epsilon\le1$. The within-$x$ response vanishes and $R_{\cal G}(\beta_0)=0$, but $\partial_{\log\beta} R_{\cal G}(\beta_0)=\beta_0^2\operatorname{Cov}(y_0,e_{\cal H}(y))/\epsilon$. Since the mean axial tilt $I_2(s)/I_1(s)$ is nonnegative increasing (derivative is its variance), $e_{\cal H}'(t)\ge5$. The independent copy covariance identity gives the lower bound $5\beta_0^2\operatorname{Var}(y_0)/\epsilon$. The variance is comparable to $\beta_0^{-2}$: choose two disjoint compact intervals for $\beta_0(1-y_0)$ inside $(0,1)$ on which the preceding density bounds give positive uniform probabilities. Here $a=\epsilon+E|U|\asymp1$, so the exact structure permits an order-one raw score contact and an $\epsilon^{-1}$ final relative derivative. This disproves a general claim of contraction for signed ratios without signed-vacuum conditioning, even on the correct native action.

## 4. Numeric certificate method for the actual six cofactor rows

Actual between-contact targets are $C_j=E_W[(F_j-I_j F_v/I_v)e_{\cal H}(y)]$ with the exact signed $I_j=E_W F_j$. Compute from the full native 35×35 cofactor interpolation and exact sphere expansion; all outside roots and AP marks match the previous interval certificate. For $t=y_0$ put $\lambda=\beta^2(26+10t)$ and $B(\lambda)=\sum_{k\ge0}(\lambda/4)^k/(k!(k+1)!)$. The nontrivial portion of $e_{\cal H}$ is $2\lambda B'(\lambda)/(\beta B(\lambda))$. To certify a fast Taylor remainder on the real interval, consider the radius-one radial 4-ball solution $u$ with $(\rho^3u')'=\lambda\rho^3u$, $u(1)=1$, regular at zero. If $\operatorname{Re}\lambda>0$, the positive radial Dirichlet Laplacian $L$ gives $u=L(L+\lambda)^{-1}1$ in the Hilbert-space sense, $\|u\|_2\le\|1\|_2=1/2$. Integrating the ODE, $|u'(1)|=|\lambda\int_0^1 u\rho^3d\rho|\le|\lambda|/4$. Now $u'(1)/\beta=2\lambda B'(\lambda)/(\beta B(\lambda))$. On $|t|=5/2$, $\operatorname{Re}\lambda>0$ and the bound is $(51/4)\beta$. Thus the order-38 Taylor remainder on $[-1,1]$ is at most $(51/4)\beta(2/5)^{39}/(1-2/5)$. For the interval Taylor coefficients, truncate the positive independent power series in $\lambda$ at order 220; each omitted coefficient is bounded by twice the next term evaluated at $t=1$, since successive ratios are then bounded by $1/2$. Triangular division through degree 38 handles $B'/B$, with the coefficient of derivative generated from the retained order-39 $B$ term. Insert into the exact angular expansion, translating only one-leaf scalar powers. Exponential/Wilson-series omission is independently included with the actual real-envelope $|e_{\cal H}|\le 11$. Both sources and contacts in the original frozen frame remain in the row data. Results are recorded below only after replay completion.

Across longer nested paths use κ_{L,M}=H_L/H_M (or A_L/A_M for the least-second-moment lift), with H_L=P_L H. The same-history product κ_{L,M}κ_{M,K}=κ_{L,K} holds pointwise on nonnull cells and the logarithmic derivative contacts telescope. There is no need to multiply local variance constants if an endpoint comparison can be established. The A-ratio lift remains exactly isometric from any endpoint to the fine law for any nested disintegration, while the smooth H-ratio lift requires its endpoint conditional higher-moment bound. The two-fiber uniform bound above does not establish that higher-moment estimate over macroscopic blocks.

The least-norm comparison is among admissible lifts supported on {A>0} up to W-null sets; raw mass on a positive-measure {A=0} would not be an estimator under ν. The native nonzero polynomial row family has W(A=0)=0, so this support condition holds automatically here. The exact dual-number replay `check_exact_two_level_signed_contact.mjs` passed 5,900 comparisons, including 100 deliberately vanishing intermediate signed-vacuum cells, both lift cocycles, and exact squared-norm equality for the A-lift.

### Actual native signed between-level contact (replayed)

The standalone `check_n36_two_level_protected_gauge_drift.mjs` completed 1,225 actual cofactor evaluations, three off-grid checks, complete outward angular integration, and the certified projected marginal score (uniform Taylor error <9.21×10⁻¹⁴). The six outward intervals for 10¹⁸ times the between contact, in physical cofactor output order, are:

| row | 10¹⁸ C_j |
|---|---|
| 0 | [−1.891339, −1.891292] |
| 1 | [−0.464730, −0.464713] |
| 2 | [2.490625, 2.490691] |
| 3 | [1.015119, 1.015165] |
| 4 | [−1.176745, −1.176724] |
| 5 | [−0.494405, −0.494385] |

All six exclude zero. This quantifies the error made by replacing a conditional Wilson force by its global mean in each signed physical row, even with correct normalization and without changing the frozen exterior. It is a two-level block fixture, not a sign theorem for all exteriors or a full Ward closure.

The six contacts were also propagated through both normalized native Ward products. With $P=2(I_1I_2-I_0I_3)$ and $\widehat\delta=-2(I_4I_1+I_5I_0)$, the omitted between contribution to $\partial_\beta(P/I_v^2)$ is in $[15.412,15.417]×10^{-33}$, and to $\partial_\beta(\widehat\delta/I_v^2)$ it is in $[-12.255,-12.253]×10^{-33}$. The independent exact decimal-interval propagation `check_between_contact_normalized_ward_products.mjs` verified both sign brackets. This rules out cancellation of the missing contact in either complete product on the frozen native fiber.

The conditioning counterexample can also obey the varied-leaf center parity of adjoint cofactor polynomials. Replace the frozen test row by $U=\beta_0(y_0^2-E_{\beta_0}y_0^2)$. In the independent-copy covariance formula the integrand for $(y_0^2,e_{\cal H}(y_0))$ is nonnegative on $y_0,y_0'\ge0$, and strictly at scale $\beta_0^{-2}$ on two distinct positive scaled caps. Near $y_0=1$, $d(y_0^2)/dy_0\ge1$. Negative-cap contamination is exponentially small by the effective Wilson potential gap. Thus for all sufficiently large stiffness the same $c/\epsilon$ relative obstruction holds with a center-even degree-two numerator and degree-zero vacuum. This remains a structural witness on the native law, not an assertion of an unphysical replacement in the actual Ward proof.

### Independent full-score and extracted within-cell term

The standalone `check_n36_full_beta_score.mjs` independently retained the exact original fine score $E=5x_0+5y_0+x\cdot y$. In the cofactor moment series it raises a scalar degree for the first two summands, and differentiates the entire interleaf exponential for the last, with the shifted factorial tail tracked separately. It gives full frozen-row covariance values in units 10⁻¹⁸ of approximately `[-3.6463361265, -0.9309650960, 4.8000563654, 2.0320502568, -2.2673248728, -0.9892852828]`, each exact fixed-point interval excluding zero by a large margin. Subtracting the independent between certificate above gives the following outward within intervals (same units):

| row | within |
|---|---|
| 0 | [−1.755045, −1.754997] |
| 1 | [−0.466253, −0.466235] |
| 2 | [2.309365, 2.309432] |
| 3 | [1.016885, 1.016932] |
| 4 | [−1.090601, −1.090579] |
| 5 | [−0.494901, −0.494880] |

Both covariance components are nonzero and have the same sign for each physical row in this fixture. The full normalized frozen-row Wilson derivatives for $P/I_v^2$ and $\widehat\delta/I_v^2$ are respectively about $29.13352×10^{-33}$ and $-22.41417×10^{-33}$. The lost between-level component is about 53% and 55% of those responses, respectively. “Full” here refers to the Wilson-weight change on the frozen actual exterior and fixed cofactor rows, not to integrating outside fields or any additional explicit parameter dependence of readout conventions.

Independent root replay completed both complete native 1,225+3 cofactor solves and outward computations (both exit 0), 5,900 exact conditional algebra checks and signed normalized products. Only fixed-exterior responses have been shown.