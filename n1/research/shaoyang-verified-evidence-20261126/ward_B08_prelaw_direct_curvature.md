# B08: actual predicted plaquettes are positive in the N48 pre-noise law at sufficiently large bare Wilson beta

Fixed original thermal (48\to16) first step, bare (|m|\le1/2592), and any **fixed original** October StepData satisfying its `Branches` conditions. Source anchors: [#163 head 29674ccc](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/163); [actual first N48 lift, Eq. (29)/(36)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9ce8a0d8426c15488b61b60059a7ffa06b4021a0/n1/research/cliff40_20261126/14/ward_period/ward_period_conditioning.md#L515-L632); October Patch.lean blob `1ba0ee683120d9355e9501b8139a31e8b8b752b8` and Block.lean blob `b5b53828c5fb3fe94e1a69a4b0a24625371290ad`; see [all-tag anchor source](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/166) and [local orbit reduction](ward_B08_local_gauge_orbit.md). The original pre-noise law is exactly
$$
 d\mu_{\rm pre}(U,t)=I_1^{-1}e^{-\beta_W S_g(U)}f_m(U)\ell(U,t)dH(U),
$$
with the actual first positive oriented Pfaffian f_m and the complete original tag distribution. The actual predicted links (Q_e(U,t)) are measured before any noise pullback. Neither `beta_noise` nor a supplied/guesstimated k belongs to this law.

## Uniform local curvature comparison for every original tag

Let r=(J+3)L be the source patch radius, L=3 here, and (delta=\max_p\mathrm{chord}(U_p,I)) in the fundamental representation. Work on the periodic pullback to the integer cover. Any closed lifted path of length (ell) is a zero-displacement word, so sorting its signed unit steps by axis and canceling adjacent inverse runs gives the trivial word. Each swap of different axes pays one physical plaquette chord (conjugation, inverses and orientation preserve that chord). At most (ell(ell-1)/2) swaps are needed. No distinctness of those plaquettes is required for this upper bound; no torus homotopy or holonomy quotient is taken.

For the anchored site-frame comparison, a center-to-offset path has length at most 4r and an offset-to-offset path at most 8r. Thus any actual pair deviation (W_{xy,k}=T_x T_{x\to y,k}T_y^{-1}) has chord at most (128r^2\delta). The actual axial fallback difference from T is a similar closed path of length at most 16r, giving the same bound. Put (x=128r^2\delta). Plugging (A,B_z,B_0\le x) into the all-minimizer anchored bound yields frame error at most (4x/\sqrt{1-2x^2}\le5x) for (x\le1/100); this is uniform over every tag and tie. The connector formed with the two ideal axial frames differs from the central length-L travel by a closed lifted word of length at most (8r+2L\le10r), thus chord at most (50r^2\delta). The actual connector differs from that travel by at most (2\cdot5x+50r^2\delta<11x). All original fallback connectors have this bound. The best normalized quaternion mean does too, since its mean scalar projection onto the target is positive for radius (11x<\sqrt2), and normalization does not reduce that projection. If x=0 all connectors equal the central travel exactly. The estimates need no continuity of the classical branch selector.

Multiply the four coarse predicted links around any plaquette and compare to the four central length-L travels. Their central loop is an L-by-L lifted rectangle and costs at most (L^2\delta); each actual predicted link contributes at most 11x. Hence
$$
 \mathrm{chord}(Q_p,I)\le44x+L^2\delta<1/2
 \quad\text{whenever}\quad
 \delta\le\delta_0:=1/(12800r^2).
$$
It follows that the actual normalized trace (	au(Q_p)=1-\mathrm{chord}(Q_p,I)^2/2\ge7/8) on this whole domain, for every tag. In particular all true fundamental flat fields, including flat fields with nontrivial torus holonomies, have (Q_p=I). This reasoning avoids requiring a global comparison to the trivial link field, which would wrongly exclude such holonomies.

## Grounded all-mass Wilson concentration and explicit cutoff

Let (V_f=48^4), (V_c=16^4), and choose (epsilon=\delta_0/(16\sqrt{V_f})<1). On the bad event (delta>\delta_0), the original Wilson action satisfies (S_g=\frac12\sum_p\mathrm{chord}(U_p,I)^2\ge\delta_0^2/2). For the *normalizer lower bound only*, use the small all-link identity window of individual chord ≤ε. Every plaquette then has chord ≤4ε and (S_g\le48V_f\epsilon^2=3\delta_0^2/16). This lower bound on total mass does not cut the integration down to this window. A single normalized fundamental Haar link ball has mass at least (epsilon^3/24): integrate angles (	heta\le\epsilon) where chord ≤θ, using ((2/\pi)\sin^2\theta\ge8\theta^2/\pi^3) and (pi<4). The original tag sums are exactly 1 and contribute no penalty. Finally
$$
 3^{-6V_c}2592^{-6V_f}\le f_m(U)\le3^{-6V_c}10^{6V_f}
$$
holds all compact U and m in the cap, from the actual first-lift gap, positivity, and (|D_W+Q_1^\dagger Q_1|<10). Therefore
$$
 \mu_{\rm pre}(\delta>\delta_0)
 \le C_*e^{-5\beta_W\delta_0^2/16},\qquad
 C_*=(25920)^{6V_f}(24/\epsilon^3)^{4V_f}.
$$
For (eta_W\ge[16/(5\delta_0^2)]\log(4C_*)) this is ≤1/4. On the complement (-1\le\tau(Q_p)\le1) still, so the result is the uniform strictly positive actual pre-noise expectation
$$
 E_{\rm pre}\tau(Q_p)\ge (7/8)(3/4)-1/4=13/32
$$
for every coarse plaquette p. This explicit cutoff is extremely conservative; r is the actual stage value and not chosen to produce a numerical example.

## Precisely what it buys the native stripe

The separately checked local-orbit expansion now has positive actual coefficient (A=h^2\sum_{(0,1)p}E_{\rm pre}\tau(Q_p)/128\ge208h^2). If one varies the auxiliary noise parameter independently, the finite remainder bound there even proves (C\ge k^4 A/2>0) whenever (0<kE\le1/2), (k^2\le45(208h^2)/E^6), (E=4\cdot16^4): use (cosh(kE)-1<1/4), (R_6\le2(kE)^6/720). These are an optional **two-parameter** sufficient domain, not a running solution. In particular a physical reset may fix or increase its true (k=\beta_{\rm noise}\mathrm{penalty}) when (eta_W) grows. The result neither moves k down nor supplies beta atlas, background/add, response gain, or a signed second-layer bound. No physical opposite face or B08/C15 closure follows. No remote modifications.

## Local quadratic replacement and summed-plane pressure route

No event threshold or global maximum is needed to bound the *stripe average*. For a coarse plaquette p, read a fine lifted Chebyshev box of radius (R=16r+2L+2) about its embedded lower corner and let (delta_p) be the largest chord of fine faces with anchors in that box (projected periodically, keeping the original orientations). Every elementary swap in the word arguments above has its face in this box: every rearranged word has length at most 16r and begins at an embedded endpoint displaced by at most L along each coordinate, and the two remaining margin steps contain negative-step face anchors. This is a safe finite cover, not a proof of essential dependence. With (x=128r^2delta_p\le1/10) the same inequalities (4x/\sqrt{1-2x^2}\le5x), (11x<\sqrt2) apply. Hence the plaquette chord is at most (a\delta_p) with (a=5632r^2+L^2). For (x>1/10) this bound also follows from the universal chord cap 2, because (a\delta_p>4.4). Thus every actual tag obeys the global local inequality
$$
 \mathrm{price}(Q_p)\le\tfrac12 a^2\delta_p^2
       \le a^2\sum_{p'\in\mathrm{Box}(p)}\mathrm{price}(U_{p'}).
$$
Each fine face lies in at most (O_R=(\lfloor2R/L\rfloor+1)^4) boxes for the coarse plaquettes of the fixed (0,1) plane: their anchor sites have stride L; count offsets in the lifted interval and use periodic deduplication, which cannot increase the count. Therefore
$$
 \frac1{V_c}\sum_{p\text{ in }(0,1)} E_{\rm pre}\tau(Q_p)
 \ \ge\ 1-81a^2 O_R\frac{E_{\rm pre} S_g}{V_f}.
$$
This only asks for a single extensive action expectation divided by volume. It does not require exact shift invariance of the first Pfaffian or predictor.

For completeness the pressure comparison uses fixed m and the original first lift. With (G(\beta)=\log\int e^{-\beta S_g} f_m dH), convexity gives (E_{\rm pre}S_g\le 2[G(\beta/2)-G(\beta)]/\beta). At (eta\ge1), take the identity product link window (epsilon=\beta^{-1/2}) for the normalizer lower only. There (S_g\le48V_f/\beta) and Haar mass at least ((\epsilon^3/24)^{4V_f}). Using the same all-compact first-lift f_m bounds at the two couplings gives
$$
 \frac{E_{\rm pre} S_g}{V_f}
 \le\frac2\beta\left[48+6\log(25920)+4\log24+6\log\beta\right].
$$
The resulting fixed-patch average predicted plaquette is strictly positive once this explicit RHS is less than (1/(81a^2O_R)). This is uniform in volume for fixed r and the authenticated all-compact first-lift estimates, but it does not control a patch size r varying along an actual admitted history. Neither this average estimate nor its pressure supplier chooses the physical noise parameter.
