# A native short-clock negative cone calibrated by one separated long clock

Input: draft #268 at d1091c5cd47ef31d0a43db08553761c9b096e882. Use the original Wilson–Majorana positive AP physical transfer (where available), oriented original signed vacuum, and the same complete one-slice odd source family at all clocks. Let \(A_j\) be the polarized vacuum-normalized real symmetric Gram of this family, at separated integer clock \(j\), and use two original thermal arcs. Retain the precise original spatial dressing, clover, spin seam and source completion. No contact or divided conditional Pfaffian is used. The simultaneous positive thermal matrix measure \(M\) has
\[
 A_j=\int K_j(g)\,dM(g),\qquad K_j(g)=\frac{e^{-jg}+e^{-(N-j)g}}{1+e^{-Ng}},
\]
where \(g\) is the absolute transition gap in transfer units. Infinite-gap modes do not enter any interior clock.

Let \(1\le j<j+h\le N/2\) with disjoint coherent supports, and choose a third disjoint clock \(0<\ell\le N/2\). Put \(\rho=K_{j+h}(G)/K_j(G)\) for any \(G>0\). Then the generic low-window lower certificate of [two separated clocks](AP_NATIVE_ODD_SEPARATED_CLOCK_CONTRAST.md) has a complementary directly measurable **upper** cone:
\[
 \boxed{ A_{j+h}-\rho A_j\preceq(1-\rho)e^{\ell G}A_\ell . }\tag{1}
\]
In fact monotone decrease of \(K_{j+h}(g)/K_j(g)\) makes the left integrand nonpositive for \(g\ge G\), and on \(g<G\) it is at most \((1-\rho)K_j(g)\le1-\rho\le(1-\rho)e^{\ell G}K_\ell(g)\). At zero the pointwise inequality is immediate; at infinity both sides vanish. Integrate against \(M\) in Loewner order. The correction is controlled by **the original third separated read**, not by contact mass, a proxy transfer or an upper estimate of the short raw scale. Any certified Loewner upper interval for \(A_\ell\) and lower interval for \(A_j\) give an upper enclosure. With \(r=e^{-G}\) chosen rational, \(\rho\) and \(e^{\ell G}=r^{-\ell}\) are exact rationals and (1) is a same-weight polynomial-cofactor contrast. For a three-clock test on numerical data, one can carry its same-field error or covariance rather than subtract three divided fixed-field approximations.

## A strict negative margin on the native donor strip

Work in a fixed strict strip \(-b/\beta\le m\le0,\ b<b_{\rm pole},\ \beta=4\log N\). For the actual complete dressed magnetogluino families of [the transition-window theorem](AP_NATIVE_ODD_TRANSITION_WINDOW.md), take \(\ell=\lfloor N/3\rfloor\) and an orthonormal collection of real deterministic spatial profile vectors. All normalized real linear combinations obey the same bounds, so the original signed normalized cofactor estimate gives
\[
 A_\ell\preceq C N^q e^{-\kappa\ell/\beta}I .
\]
The constants are uniform in direction and in the in-slice covariant heat duration of those families; coefficient norms and all AP paths are the same as in the donor. Compare two short clocks \(j,j+h\), including fixed separated clocks, or any with \(j+h\le(1/2-\eta)N\) for fixed \(\eta>0\). Their separation relative to the support of the coherent insertions remains required. Choose \(G\) with \(c_1/\beta\le G\le\kappa/(2\beta)\), where \(c_1>0\) is fixed. For exact comparisons one can choose \(r=1-d/\lceil\log_2N\rceil\) with sufficiently small fixed positive rational \(d\), because \(d/L\le-\log(1-d/L)\le2d/L\) for \(L=\lceil\log_2 N\rceil\) and large \(N\). The upper remainder in (1) is then
\[
 (1-\rho)\, C N^q e^{-\kappa\ell/(2\beta)}I.
\]
For a candidate physical window \(G_0=-\log(1-a/N)\) with fixed \(a>0\), let \(k_0=K_{j+h}(G_0)/K_j(G_0)\). Its sign test satisfies the stronger upper bound
\[
 A_{j+h}-k_0 A_j
 \preceq
 \min(h/\beta,1)\left[-c_2 A_j+C' N^q e^{-\kappa\ell/(2\beta)}I\right].
 \tag{2}
\]
To see the constants, \(\rho\le e^{-hG/2}\) follows by integrating \(\partial_x\log K_x(G)=-G\tanh((N/2-x)G)\) and \(\tanh(\eta N G)\ge1/2\) eventually. Also \(\rho\ge e^{-hG}\) and \(k_0\ge e^{-hG_0}\) by the same derivative formula. Hence \(1-\rho\le\min(hG,1)\lesssim\min(h/\beta,1)\), and
\[
 k_0-\rho\ge e^{-h G_0}(1-e^{-h(G/2-G_0)})\gtrsim\min(h/\beta,1),
\]
since \(h\le N/2,\ G_0=O(1/N)\), and \(G/2-G_0\ge G/4\) eventually. Subtract \((k_0-\rho)A_j\) in (1) to get (2).

In any actually observed profile subspace where \(A_j\succeq c_3N^{-p}I\), (2) certifies a **strictly negative** native contrast with a margin of order \(\min(h/\beta,1)N^{-p}\), not simply an exponentially small upper bound on positivity. For fixed \(j,h\), division by the positive candidate \(1-k_0\asymp h/N\) shows the normalized two-clock certificate is negative by at least order \(N^{1-p}/\beta\) on this strict-strip control. More generally the inequality works on each Rayleigh direction given its actual separated \(A_j\), without needing a full-dimensional lower bound. This requires no assumed short-clock positivity beyond native transfer itself, but the polynomial short-clock floor is an explicit hypothesis on the chosen direction; it is not inferred from an equal-time CAR contact. Hence (2) distinguishes a direction with genuine measured short signal but the wrong gap from one whose short signal is just too weak to certify. The native two-clock test at a tuned mass outside the donor strip, and the actual location of that mass, remain open.

[Exact finite rational AP cone replay](check_ap_native_short_clock_negative_cone.mjs).
