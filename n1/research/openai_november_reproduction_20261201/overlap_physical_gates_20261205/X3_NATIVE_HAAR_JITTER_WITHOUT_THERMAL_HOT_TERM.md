# X3: native Haar jitter bypasses the thermal hot term

## Setup
Fix the actual relative/AP history, its Wilson and smooth collar weight \(W\), and the original raw real full-source mark \(n\). On the full finite Haar space use \(f=W|n|\), \(Z_{\rm abs}=\int f>0\), and \(\mu_{\rm abs}= f\,dU/Z_{\rm abs}\). No replacement Pfaffian or change of the signed observable is made. Assume \(f\) has bounded directional variation in the selected links; the distributional formulation works if the native mark on the collar has a singular derivative. For each literal endpoint \(i=x,y\), select the actual 12/13 clover links described in the native cold frame note. The two links in a frame are distinct, occur once in their respective clovers, and do not occur in the other clover. To use the two-frame improvement all four links must additionally have no cross incidence. Denote
\[
 J_i=\frac1{Z_{\rm abs}}\sum_{\ell\ {\rm selected\ at}\ i}\sum_{a=1}^3
       |D_{\ell,a} f|(\text{full Haar space}),
\]
with unit right-multiplication Lie generators. It is the original absolute-mark BV pressure, not a pressure under the unmarked, positive, or diagnostic law.

## Noise on native links, not on a truncated thermal cell
Draw independent normalized Haar noise on the radius \(r_i\) SU(2) ball in each link at endpoint \(i\), and right multiply the links. The kernels act on the full compact Haar space. Starting \(\mu_{\rm abs}\)-almost surely within the strict hard cap, all possible jittered **target** faces are in a fixed positive-trace chart for \(r_i\le r_0\), where \(r_0\) is absolute. Jittered configurations need not themselves remain in the collar or thermal energy shell; the frame polynomials define the event there and the denominator always stays the original law. There is no quotient or ratio of collar factors at jiggle endpoints.

For fixed starting configuration and frozen exterior of the selected links, multiplication or inversion with frozen unit quaternions is a Haar isometry. Each selected clover target face's jittered imaginary coordinate therefore has density \(\le C r_i^{-3}\) in a Euclidean ball of radius \(C r_i\), with arbitrary center. The two color-dependent coordinates are conditionally independent **under the added noise**. The actual curvature maps \(F=A+c u\), \(G=B+c v\) (or the fixed nonsingular strict-cap adjoint radial map followed by translation) have the same estimates with fixed constants in original color units. For fixed \(F\), bad \(G\) lie in a cylinder about \(\mathbb RF\) with transverse radius \(\sqrt a/|F|\), hence volume \(\le C r_i\min(r_i^2,a/|F|^2)\). Uniformly for every translated \(F\)-ball of radius \(Cr_i\), \(\int |F|^{-2}\le Cr_i\). Integrating and dividing by \(r_i^6\), the noisy bad probability at one endpoint is bounded by \(C\min(1,a/r_i^4)\). This proof handles every allowed starting configuration, not just where all affected plaquettes are cold. For four distinct, cross-isolated links the two noisy frame variables are independent conditional on the start. Dyadic layering of \(\Delta_x/r_x^4\) and \(\Delta_y/r_y^4\) yields noisy upper bound
\[
 C\min\{1,s(1+\log_+(1/s))\},\qquad s=a/(r_x^4r_y^4),
\]
for \(\Delta_x\Delta_y\le a\). The bound holds for arbitrary different \(r_x,r_y\).

## Exact translation error under the original marked pressure
For a fixed right noise \(h=\exp(\theta X)\) on one selected link, Haar and the fundamental theorem (or smooth approximation for BV) give
\[
 \|R_h f-f\|_{L^1}\le |\theta|\sum_a |D_{\ell,a}f|(\text{full Haar space}).
\]
Indeed the translation along its one-parameter subgroup commutes with the derivative in its own direction, and is an isometry in \(L^1\). Differences of products of translations telescope, preserving \(L^1\), and averaging over the noises yields TV error at most \(\frac12\sum_i r_iJ_i\) for normalized probability laws. Combining the exact noise comparison with the uniform frame estimate gives, for the original literal mark on its unchanged ensemble,
\[
 \mu_{\rm abs}(\Delta_x\le a)\le C\min(1,a/r_x^4)+\tfrac12 r_xJ_x ,
\]
\[
 \mu_{\rm abs}(\Delta_x\Delta_y\le a)
 \le C\min(1,s(1+\log_+(1/s)))+\tfrac12(r_xJ_x+r_yJ_y).
\]
There is **no physical hot-loss term** and no Taylor/Cauchy auxiliary mass in either expression. The price is the actual variation pressure. For \(\widehat J_i=J_i+r_0^{-1}\), taking \(r_x=(a\widehat J_x^4)^{1/5}/\widehat J_x\) when \(a\widehat J_x^4<1\) gives one-frame bound \(C(a\widehat J_x^4)^{1/5}\). For the product, with \(b=a(\widehat J_x\widehat J_y)^4<1\), taking \(r_i=[b(1+\log(1/b))]^{1/9}/\widehat J_i\) gives \(C[b(1+\log(1/b))]^{1/9}\). Otherwise use 1. Thus a genuine bound on \(J_i\) suffices at correspondingly smaller thresholds. If the target is a sum, apply to the full \(|n|\) and explicit geometric events at each chosen pair, taking a union or keeping error budgets; no substitution of an absolute-value sum is allowed.

## Actual pressure decomposition and what remains
For smooth raw \(n\), its sign discontinuity gives no extra nodal measure: the derivative of \(|n|\) is \(\mathrm{sgn}(n)Dn\) a.e. The exact useful upper bound is
\[
 |D f|\le W |D n|+|n|\,|D W|
\]
with all original differentiated contacts inside \(Dn\). Writing \(W=e^{-\beta S}\prod_p\chi_p\), for any link \(|DS|\le C\sqrt{E_{\ell}}\) by the SU(2) identity \(|\operatorname{Im}U_p|^2=(1-\operatorname{Re}U_p)(1+\operatorname{Re}U_p)\) and the bounded local face count. The Wilson contribution is \(\le C\beta[\mu_{\rm abs}(E_\ell)]^{1/2}\), or unconditionally \(C\beta\) by the cap. For a fixed smooth nonnegative collar factor with bounded second derivatives, a one-dimensional Taylor/Jensen argument gives \(|D\chi_p|\le C_\chi\sqrt{\chi_p}\): integrate on a ray opposite the derivative, use nonnegativity and bounded second derivative, and optimize the step (compact smooth group permits all times). Its contribution per affected face is at most \(C_\chi \sqrt{\int W^{(-p)} |n|/Z_{\rm abs}}\) by Cauchy, where \(W^{(-p)}\) omits only that one collar factor for this upper bound. These estimates retain the actual normalized absolute mark and make the residual work explicit. There is no asserted uniform bound on the collar-deleted or raw derivative suppliers. Without those bounds the result is a cutoff-exact supplier reduction only, not X3 or score closure.

## Algebraic replay checks
Ordinary Markov hot terms cannot be hidden in the coupling. For testing translation variation, an integer cyclic grid exact replay uses \(\sum_x|f(x+s)-f(x)|\le |s|\sum_x|f(x+1)-f(x)|\) for nonnegative nodal integer densities, and the same estimate after mixtures of signed shifts since Haar is preserved. The geometric tube in six dimensions agrees at centered F, G with integrating \(\int_0^r f^2 \min(r^2,a/f^2)\,df\), and independent uniform model 0≤X,Y≤1 has exactly \(\Pr(XY≤s)=s+s\log(1/s)\), checking the dyadic log factor. No cyclic or centered fixture replaces a physical field in the proof.
