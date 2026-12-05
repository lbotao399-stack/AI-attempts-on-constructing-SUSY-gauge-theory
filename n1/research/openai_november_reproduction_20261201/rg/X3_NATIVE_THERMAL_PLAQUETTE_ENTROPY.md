# A volume-rate obstruction to globally near-static exteriors

This complements the full compact sparse conditional: on each original SU(2) link, a completely arbitrary fixed exterior, even at a fermion zero, does not force the neighboring plaquette into a prescribed thermal ball. Repeating on disjoint plaquettes costs volume in the **full original** gauge law with the absolute Pfaffian. For the signed integral the bound is on absolute restricted contribution relative to the total absolute normalization; explicitly keep the phase ratio to convert this to a signed relative estimate. No claim of full measure positivity.

## Setup

Write a link \(q\) as a unit quaternion and let \(q_0\) be any center fixed by its exterior. Conditional on the exterior the Wilson weight is \(e^{\beta a\cdot q}\), \(a\in\mathbb R^4\), \(|a|\le A\) uniformly by the six staples (normalization absorbed). The full Majorana Pfaffian is \(P(q)=\operatorname{Pf} A_{\rm full}(q)\), with AP signs and both arcs. It is a polynomial in quaternion coordinates of fixed degree independent of \(N,m\). Indeed one adjoint link has quadratic entries and its skew update is supported on the two endpoint spin-color fibers, a total of 24 dimensions; a Pfaffian matching can contain at most 12 varying pairs, hence degree at most 24. Do not divide by any background Pfaffian. For an exterior with identically vanishing \(P\) the absolute conditional is undefined only at a null exterior and the unnormalized inequality is trivial.

## Uniform one-link small-tube bound

For every fixed \(R>0\) there exists \(c_R>0\) such that, uniformly in actual exterior, \(\beta\) large, mass and center,
\[
  \int_{d(q,q_0)\le R/\sqrt\beta} e^{\beta a\cdot q}|P(q)|\,dq
  \le (1-c_R)\int_{\mathrm{SU}(2)} e^{\beta a\cdot q}|P(q)|\,dq. \tag{1}
\]
Use stereographic coordinates centered at \(q_0\), \(q=(1-|y|^2,2y)/(1+|y|^2)\); this follows a Euclidean rotation of the quaternion coordinates. With \(y=x/\sqrt\beta\), the Haar factor is \(C\beta^{-3/2}(1+|x|^2/\beta)^{-3}\); \(P\) is a polynomial of degree at most 48 divided by \((1+|x|^2/\beta)^{24}\). For large \(\beta\), the event lies in \(B(0,R)\). Write \(a=(a_0,a_\parallel)\), \(u=a_\parallel/|a_\parallel|\) if nonzero. Compare with \(B((2R+2)u,1/2)\), disjoint from the event. On both balls, uniformly in \(a,\beta,u\),
\[
 \beta a\cdot q(x)=\beta a_0+2\sqrt\beta\, a_\parallel\cdot x+O_{A,R}(1).
\]
The remainder bound follows directly from the rational parametrization, including its tangential remainder \(O_{A,R}(\beta^{-1/2})\). The minimum linear term on the shifted ball exceeds the maximum on the event ball; if \(a_\parallel=0\) use any \(u\). The ratio of the Wilson maximum on the event ball to the minimum on the shifted ball is thus bounded solely in terms of \(A,R\). In the finite-dimensional polynomial space of degree at most 48, the \(L^1\) norms on these two full 3-balls are equivalent, uniformly in \(u\) by Euclidean rotation; no coefficient or nonvanishing lower bound is assumed. Rational and Haar denominator factors are uniformly comparable. Thus the shifted-ball integral is at least a fixed positive fraction of the event-ball integral, proving (1). This argument works at a high-order root of the local Pfaffian.

## Iteration on actual plaquettes

Choose a deterministically periodic packing of link-disjoint elementary temporal plaquettes, size \(\ge cN^4\) (e.g. coordinate-spacing four, omitting seam if necessary for a given packing). On each plaquette constrain \(d(U_p,1)\le R/\sqrt{\beta}\); this is gauge invariant for the bi-invariant round metric. Condition on every link except a selected representative belonging to just that plaquette among the packed set, so its event is an equivalent link ball with exterior-fixed center. Every other packed event is measurable in the exterior. Iterating (1) gives
\[
 Z_{\rm abs}(\text{all packed plaquettes in their balls})/Z_{\rm abs}
 \le (1-c_R)^{c N^4}.
\]
The same proof holds for prescribed target centers if exterior data define a single ball on the representative link and every other event is independent of that link. Gauge-invariant condition about identity avoids any gauge fixing. A union of exteriors allowing at most \(\varepsilon K\) failures among \(K\) packed plaquettes is still exponentially small for \(\varepsilon\) small enough that \((1-\varepsilon)\log(1-c_R)+H(\varepsilon)<0\), by a subset union bound (subexponential prefactors are immaterial). One may instead discard deterministically any prescribed \(o(N^4)\) plaquettes intersecting original genuinely sparse time-spread active links. Such sparse release expands the fiber measure but does not remove the native near-static exterior entropy deficit.

This rules out domination by a tube in which almost all time plaquettes remain within a fixed thermal radius of flatness, even if the spatial background is the exact bounded-primitive log-product texture and the link replacements have no angular cap. The bound is not an obstruction to **typical thermal deformations** with a fixed positive density of failures or a radius growing with \(N\). For a bounded local observable, its numerator restricted to the event is bounded absolutely by its sup norm times this absolute mass; for singular inverse insertions, one should instead retain their polynomial Pfaffian minors and separately control a reference absolute normalization. Signed relative conclusions require independent \(|Z_{\rm signed}|/Z_{\rm abs}\) control. This does not settle ambient AP transport or move the score.


## Quantitative growing radius and fixed geometric tubes

The escape lower bound can be made \(c_R\ge c\exp(-C R^2)\) for \(1\le R\le\epsilon\sqrt\beta\), with universal \(c,C,\epsilon>0\) for bounded staple norm and fixed degree. Compare the event ball inside \(B(0,R)\) with \(B(3Ru,R/2)\). After \(x=Rz\), polynomial \(L^1\) equivalence is now uniform even in \(R\): the two \(z\)-balls have fixed centers/radii, modulo rotation. The rational/Haar denominators remain comparable. The expansion's normal remainder is \(O_A(R^2)\), tangential remainder \(O_A(R^3/\sqrt\beta)=O_A(\epsilon R^2)\), and the minimum leading tangential tilt on the shifted ball still exceeds the maximum over the event. The exponent cost is consequently at most \(C R^2\). Thus for \(K\gtrsim N^4\) one has the explicit ambient absolute rarity estimate \(\exp[-cK e^{-C R^2}]\). With \(\beta=4\log N\), even a sufficiently small fixed **geodesic** radius \(\rho\), i.e. \(R=\rho\sqrt\beta\), yields \(\exp[-cN^{4-4C\rho^2}]\). This does not require tuning an \(N\)-dependent radius. It applies to near-static temporal plaquettes or any packed plane and any prescribed holonomy events expressed as the corresponding SU(2) group balls.

Replay: check_X3_native_thermal_plaquette_entropy.mjs passed 5,187,903 exact quaternion/stereographic/plaquette-center/packing assertions. The finite-dimensional \(L^1\) proof and volume limit are analytic, not inferred from these fixtures.


## The same volume penalty applies before dividing Pfaffian insertions

Let \(F(q)\) be any fixed-number Grassmann insertion numerator, integrated in the complete original Majorana Grassmann variables, whose bosonic insertion coefficients are fixed-degree polynomials in each link separately (a local clover at each source qualifies; so does the usual full spatial sum). Hold all but one representative link fixed. Grassmann integration gives signed linear combinations of Pfaffian minors; deleting finitely many rows does not enlarge the 24-dimensional support of the one-link skew update. The insertion coefficients add only a fixed degree bound \(D_{\rm ins}\). Sums over sites or AP arcs do not increase this single-link bound. Thus each conditional \(|F|\) is the absolute value of a fixed-degree polynomial, and the proof repeats with \(D=24+D_{\rm ins}\), including for complex \(F\). In particular
\[
 \left|\int_E e^{-S_W} F(U)\,dU\right|
 \le e^{-cK e^{-C R^2}}\int e^{-S_W}|F(U)|\,dU .
\]
This holds directly for the exact source numerator across its Pfaffian zeros; no \(\operatorname{Pf}(A)A^{-1}\) pointwise bound, no phase-quenched substitution for the source and no assumption that an arc is negligible. If needed, a product of finitely many such integral numerators can be treated in independent link histories. The normalization on the right is the absolute inserted normalization, not the physical signed current signal; possible full-ensemble cancellations must still be controlled separately.
