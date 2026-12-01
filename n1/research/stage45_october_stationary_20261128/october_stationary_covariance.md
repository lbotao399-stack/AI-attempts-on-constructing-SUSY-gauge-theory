# A fixed intrinsic-curvature domain for the bare October conditional law

This supplements [the staircase-centered coupled-domain proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17bdd6e2b113a596c493668c7cc1841801e9cc65/n1/research/stage45_thermal_gap_followup_20261128/october_curved_covariance.md). The gauge kernel, body and mass hypotheses are unchanged. There are fixed positive \(\delta_*,g_*\) such that for \(\max_p d(V_p,I)\le\delta_*\) and \(0<g\le g_*\), the actual normalized bare conditional law has volume-uniform simultaneous Gaussian moments around a real smooth-branch stationary field \(U^0=E(V)\exp(iv\cdot\sigma/2)\), and has exponentially decaying pair covariance. The new ingredient is a relative energetic estimate for every tag around \(U^0\), including rough branches. The resulting stationary coordinates are for each fixed real \(V\); there is no claimed coarse-background analytic activity norm.

## 1. Stationary solution in a common small chart

Use the actual forest and staircase Pauli coordinates \(u\), including the exact compact Haar domain. In a fixed small neighborhood of \(u=0\), every branch is the analytic minimizing/best branch. Let
\[
 G(u)=4\left[\mathcal S(U)+\kappa\sum_e
          \operatorname{price}\bigl(V_e(Q_e^{\rm g}(U))^{-1}\bigr)\right],
 \qquad F(u)=\log f(U).
\]
Here \(Q_e^{\rm g}\) is the gauge predictor, distinct from the centered Majorana pin. The [staircase Hessian argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17bdd6e2b113a596c493668c7cc1841801e9cc65/n1/research/stage45_thermal_gap_followup_20261128/october_curved_covariance.md#uniform-positive-smooth-branch-hessian) gives a fixed positive interval for the spectrum of \(H=G''(0)\), and fixed finite range, solely from small \(\delta=\max_p d(V_p,I)\). Its proof of this Hessian does not use \(\delta\le g\). The weighted inverse argument for finite-range positive matrices then bounds the block row sums of \(H^{-1}\) uniformly. All derivatives here use the real Pauli coordinates.

Every local defect at \(u=0\) is \(O(\delta)\), so \(\|G'(0)\|_\infty\le C\delta\). Uniform finite-patch third derivatives give \(\|G''(u)-H\|_{\infty\to\infty}\le C\|u\|_\infty\) in the same chart. The pinned atom bounds in the identity proof give \(\|F'(u)\|_\infty\le C\) and \(\|F''(u)\|_{\infty\to\infty}\le C\) on all real compact inputs. Set \(\mathcal L(u)=G(u)-g^2 F(u)\). The map
\[
 v\longmapsto -H^{-1}
 \bigl[G'(0)+G'(v)-G'(0)-Hv-g^2F'(v)\bigr]
\]
is a contraction on \(\|v\|_\infty\le C_0(\delta+g^2)\) for a fixed sufficiently large \(C_0\) and then sufficiently small fixed \(\delta_*,g_*\). Its Lipschitz constant is bounded by \(C[C_0(\delta+g^2)+g^2]\), and its value at zero by \(C(\delta+g^2)\). Thus \(v\) is an actual stationary point in this smooth chart. Every face and predictor defect at \(U^0\) is \(O(\delta+g^2)\), including all lifted copies in bounded support boxes. Write \(D=\delta+g^2\) below.

## 2. Relative word fills and the predictor

Set \(w=u-v\) on the translated principal domain. The chord from \(U_l\) to \(U_l^0\) is equivalent to \(|w_l|\) by uniform constants since \(|v_l|\) is small and \(|u_l|\le2\pi\). For the lower bound, compare to the identity chord when \(|u_l|\ge 2|v_l|\) using \(d(e^{iu_l\cdot\sigma/2},I)\ge |u_l|/\pi\) and \(d(e^{iv_l\cdot\sigma/2},I)\le |v_l|/2\); otherwise both arguments lie in the uniformly invertible small exponential chart. The upper bound follows by the exponential variation formula.

For a bounded-length closed word fill, write its transport as a product of conjugates of the plaquettes introduced by sorting the word. Subtract its value at \(U^0\) by telescoping one factor at a time. Variations of a plaquette itself cost its relative matrix deviation \(\|\mathcal F_p(U)-\mathcal F_p(U^0)\|\). A variation of its conjugator costs at most \(C\sum_{\rm local}|w_l|\) times the size of the baseline plaquette defect, \(O(D)\). This last factor follows by subtracting \(I\) before varying the conjugation. All products and inversions use real compact matrices. In normalized Hilbert–Schmidt norms one obtains
\[
 \|P_{\rm loop}(U)-P_{\rm loop}(U^0)\|
 \le C\left[\left(\sum_{\rm local}
                  \|\mathcal F_p(U)-\mathcal F_p(U^0)\|^2\right)^{1/2}
                    +D\|w\|_{\rm local}\right]. \tag{1}
\]
All supports are fixed bounded boxes on the cover. The finite squared bound comes from Cauchy–Schwarz over the bounded number of factors.

For a coarse edge write \(T_e\) for its thin transport and \(Q_e(U,t)\) for the prediction of an arbitrary assignment of its site and bond tags. The actual predictor satisfies
\[
 \|[Q_e(U,t)-T_e(U)]-[Q_e^{\rm g}(U^0)-T_e(U^0)]\|
 \le C\left[\left(\sum_{\rm local}
                  \|\mathcal F_p(U)-\mathcal F_p(U^0)\|^2\right)^{1/2}
                    +D\|w\|_{\rm local}\right]. \tag{2}
\]
To prove this on a small support \(\|w\|_{\rm local}\le r_0\), choose a fixed ordered tree of the entire enlarged fine patch. Gauge both fields by their respective transports from its root. Every transformed link is a bounded closed loop, so (1) controls the difference of their complete tree-gauged arrays. Both arrays are in a uniformly small link neighborhood of identity, by the absolute word-fill bound and small \(D,r_0\). In that neighborhood \(Q_e-T_e\) is independent of the tags and has a uniform Lipschitz bound by the analytic branch construction. In returning the two outputs to the original root frames, the frame changes cost \(C\|w\|_{\rm local}\). They multiply a baseline \(Q_e^{\rm g}(U^0)-T_e(U^0)\) of size \(O(D)\), by the absolute predictor bound of the identity proof. This gives (2). On the remaining supports \(\|w\|_{\rm local}>r_0\). Use the absolute bound (3) from the identity proof for both terms on the left. Their upper bound is the relative plaquette norm on the right plus \(C D\). The latter is at most \(C D\|w\|_{\rm local}/r_0\), proving (2) also for fallback tags. The gauges used in the two comparisons transform \(Q_e\) and \(T_e\) by the same root matrices by the anchored frame covariance.

In the actual forest coordinates an internal link is its root loop. For a crossing link, \(U_l T_e^{-1}\) is such a loop, and its relative variation is controlled by (1). Combine these comparisons with (2) and
\[
 \|T_e(U)-T_e(U^0)\|
 \le \|Q_e(U,t)-Q_e^{\rm g}(U^0)\|
 +\|[Q_e(U,t)-T_e(U)]-[Q_e^{\rm g}(U^0)-T_e(U^0)]\|.
\]
Square and sum with bounded incidence, then absorb a \(C D\|w\|\) remainder for small fixed \(D\). Therefore the sum of the squares of the relative fine faces and relative tag predictions dominates \(c\sum |w_l|^2\), uniformly in every tag assignment and the finite volume.

## 3. Complete relative energy and marginal regularity

At \(U^0\) every face and prediction defect is \(O(D)\). For the two types of local unitary maps \(A(u)=\mathcal F_p(U)\) or \(Q_e(U,t)\), the scalar cost with target \(B=I\) or \(V_e\) is \(\frac12\|A(u)-B\|^2\). Subtract its baseline value and the derivative in the analytic branch at \(v\). The exact result is
\[
 \tfrac12\|A(u)-A(v)\|^2
 +\operatorname{Re}\langle A(v)-B,\ A(u)-A(v)-A'(v)w\rangle. \tag{3}
\]
On a sufficiently small support the nonlinear bracket has norm at most \(C\|w\|_{\rm local}^2\) by the common analytic neighborhood. On the complementary supports the bound follows from compactness, the bounded linear derivative, and \(\|w\|_{\rm local}\ge r_0\). The same split bounds \(\|A(u)-A(v)\|\le C\|w\|_{\rm local}\) on all compact fields and tags. Thus the last term of (3) costs at most \(C D\|w\|_{\rm local}^2\). Sum the positive first terms controlled in Section 2, pay the \(O(D)\) error with bounded incidence, and pay the Pfaffian Hessian error \(C g^2\sum |w_l|^2\). The common linear terms cancel by \(\mathcal L'(v)=0\). The exact resulting relative full energy on every subset with the other \(w_l=0\) has common lower and upper bounds \(c\sum_l|w_l|^2\) and \(C\sum_l|w_l|^2\), before scaling by \(g^{-2}\). To pass from a complete tag energy to the actual relative logarithm, use the normalized tag weights at the current field and the fact that the baseline prediction and its extracted linear term are independent of those tags.

Two-region regularity follows by writing the exact local bond-tag factors with their common reference value and linear terms factored out, and then deleting crossing factors as before. The factored ratio lies between \(\exp[-C\sum_{\rm local}|w_l/g|^2]\) and its inverse by (3). The norms entering (3) include every variable of both site patches that control its tags and connector. A shared surviving tag from different regions has unchanged stationary patch and hence a tag-independent frame. The reduced product exactly factors. The original bounded incidences and Pfaffian mixed Hessian estimates give the same summable regularity in \(w/g\), without an additive \(\delta^2/g^2\) per site. The Haar reference in the shifted principal domains has uniform Gaussian moments and fixed bounded-cube lower normalization, since \(v\) is uniformly small. The periodic Ruelle argument consequently gives simultaneous Gaussian moments of the actual \(w/g\) at each fixed \(\delta\le\delta_*\).

Finally whiten the finite-range positive matrix \(G''(v)\), which remains uniformly close in weighted row norm to \(G''(0)\) by the same small-chart derivative estimates. It has a common positive spectral interval. The exact constant and linear terms, including the gauge linear term after whitening, are respectively scalar and singleton costs for replicas. Every further estimate of the coupled-domain whitening proof now uses the uniform \(w/g\) moments and the same smooth branch near \(U^0\). Therefore the replica estimate gives the exponential pair covariance on the fixed intrinsic curvature rectangle, with no relation between \(g\) and \(\delta\).

The proof supplies an actual first bare conditional-law estimate. It leaves open a repeated interacting body, the all-degree connected source radius, and physical signed coarse normalization.

The [stationary response proof](README.md) establishes the connected analytic dependence of the stationary field and of its stationary and Gaussian scalar contributions.
