# R135 — constant-time curvature-squared information by the actual flagged gauge-orbit observation

D06 Issue #300 / evidence PR #303, original Wilson–Majorana only. Input `ddd667919c9a2d205a71f77ab8ef883f2dd2ddf3`, frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`, operator Renko6626, native Dot independent research lane r135_orbit_middle. Original strict inner subpole, equal even all-AP signed gauge calendar, beta=4log N (also the same fixed K>0 general calendar); gauge periods periodic. No Codex, route change or score; no claim of full D06 or physical middle closure.

**Actual advance:** on the literal gauge-orbit noisy observation channel of R85/R134, for every sufficiently small fixed numerical t0>0 and every deterministic set S of s observed stored links, independently of its size,

    I(O;J_S(t)) <= C s t² [beta^-2 + exp(-cN)] ,    0 < t <= t0.            (1)

Here O=[U] is the hidden gauge orbit, and R84's actual fixed-plaquette curvature second moment is used. The R134 bound C s[t^4/beta²+t^4 exp(-cN)+exp(-c/t)] remains sharper at very small t; take their minimum. New (1) removes the bad-radius information floor uniformly at fixed positive t (rather than t=O(1/log beta)). The t² instead of t^4 price comes from revealing auxiliary flags on the same observation; neither t~beta nor the complete H3 angular estimate is settled. This is a genuine observation-channel estimate, not a new hidden gauge model or an assumed mixing theorem.

## Exact input and hypotheses

- `observation134.md` `85075931978ed840c8ded1a6905d6971b9dc17e0` and independent `observation_review134.md` `9deed0288f35e99bc727e06d567de1c7c54e3c7a`: literal R134 noisy quaternion observation, independent radii, actual invariant orbit averaging, tree gauge fixing and short nonabelian chord filling, and its curvature-squared log comparison.
- `actual_noise_localization.md` `5bfded6d3b6d93a0eddba199b4398323e53ac015` (R85) §§1–3, actual conditional-observation posterior and invariant source comparisons; `center_quotient_covariant_transport.md` `cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9` (R84) §1, actual E(1−Tr_2 U_p/2)^2 <= C beta^-2 on each fundamental plaquette; `actual_scalar_source_entropy.md` `ef917c7b875f30f4472b435d31505faea48424c1` (R87) §§5–7, invariant source-entropy and bounded conditional variance transfer, plus `lift_score129.md` `ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671` §3 for the refined same mass estimate.
- `compressed_gibbs_heatbath.md` `69cec95f49d52927e6a12e564e7cd27e2de68d43` (R78) and new `collective134.md` `97ad7d945335f44be0571344c4142ff9559f9e96` / `clip_entropy134.md` `910b34a068585baa255d1135b4571d86ac7204f4`. Thus the positive prior mu_r, the native positive held lift mu_l, and the genuine new gap-matched representative mu_c each obey the same actual fixed fundamental plaquette bound, via the bounded local-observable superpolynomial comparison at each mass, not transfer of any extensive exponential moment. The prior is gauge invariant; the radii calculation is independent of its mass or any center marks. No conditioning of a signed law.

Throughout, t is the **auxiliary** information time, not physical transfer energy. The S graph is the simple bounded-degree (at most 8) nearest-neighbor graph of stored fundamental links with N>4, girth at least four, any deterministic S (not necessarily full lattice, contiguous or a collar). No independence of hidden plaquettes or fields is assumed.

## 1. Exact positive, orbit-independent Bernoulli flag realization

Given U and independent uniformly Haar site gauges g, the conditional observations are J_e=t(g_x U_e g_y^-1)+W_e(t), W_e iid N(0,t I_4). Gauge invariance gives the same joint law of (O,J) as the original unaveraged experiment, not the same joint law of a hidden coordinate frame with J. Let R_e=|J_e| and theta_e=J_e/R_e in S^3. R is the genuine iid noncentral Gaussian norm array, independent of both U and g. At fixed r>0, direction density relative to S^3 Haar is

    k_r(theta,u) = exp(r theta·u)/M(r),    M(r)=int exp(r theta·v) dv.

Both integrations in theta and u give 1. Since exp(-r)<=M(r)<=exp(r), exp(-2r)<=k_r<=exp(2r). Define

    p(r)=min(1,8r),
    h_r(theta,u)=1+(k_r(theta,u)-1)/p(r)       (r>0),
    h_0=1.

When 0<r<1/8, |k_r-1|<=2 exp(1/4) r<4r, hence 1/2<=h_r<=3/2. For r>=1/8, p(r)=1 and h_r=k_r strictly positive (not necessarily bounded independently of r, and no such assumption is made). The normalization in either variable is exact, and

    k_r = (1-p(r)) 1 + p(r) h_r.                                      (2)

Thus after sampling the true R, draw independent Bernoulli A_e with parameter p(R_e), independent of (U,g) given R. If A_e=0 take theta_e independently uniform; if A_e=1 sample it with density h_{R_e}(theta_e,g_x U_e g_y^-1). The direction law after forgetting flags is exactly the native one. Neither an erased true link nor any hidden gauge data is revealed. In particular flags and radii jointly are independent of O. By information monotonicity (chain rule for the nonnegative conditional KL),

    I(O;J_S)=I(O;theta|R) <= I(O;theta,A|R)=I(O;theta|R,A).             (3)

We use the enlarged experiment only for an upper bound. Conditional on R,A the active edge set E={e:A_e=1} has independent inactive uniform outputs. The likelihood on E after averaging all site gauges factors by vertex-disjoint **connected components** gamma of E (not by disjoint cycles):

    L_{gamma,U}(theta_gamma) = int_(g vertices gamma) prod_{e in gamma}
                       h_{R_e}(theta_e,g_x U_e g_y^-1) dg.            (4)

These are positive finite normalized output densities. Factorization holds for every fixed U and R,A (no claim of conditional independence of different hidden components after U is integrated). If gamma is a tree, successively integrate leaf site gauges using int h_r(theta,u)du=1; the *whole* likelihood is identically 1, for every tree orientation, every radius, every U. A component that contributes must contain a cycle and hence has at least four stored edges. We count all sets connected in the full graph, so this remains true for components with arbitrarily many attached tree branches.

## 2. Component log curvature bound uniformly including unbounded large radii

For a hidden chord u(lambda) moving on its S^3 geodesic with speed v while theta is fixed, write B_r(lambda)=log h_r(theta,u(lambda)). Left and right quaternion rotations acting on u are isometries, so speeds are unchanged by any frozen endpoint gauge rotations. The radial normalization M(r) is independent of u and theta. For p=1, B_r'=r theta·u' and B_r''=r theta·u'', with |u'|=v and |u''|=v². For p<1, the explicit derivatives of h are k_r'/(8r) and k_r''/(8r), where

    k_r' = k_r r theta·u',     k_r'' = k_r [r theta·u''+r²(theta·u')²].

Here |k_r|<=exp(1/4), h_r>=1/2, and h'=O(v), h''=O(v²), with no small-r inverse singularity. Because B''=h''/h−(h'/h)², both ranges imply uniform

    |B_r'|<= C(1+r) v,     |B_r''|<= C(1+r)² v².                       (5)

At r=0 the constant reference is harmless; the event R=0 has probability zero at t>0. (5) applies to the residual even for arbitrarily large r, with just polynomial dependence of the log derivatives. This is how large-radius observations are paid, not set to a uniform density or dropped.

For any connected component gamma with m=|gamma|, choose a deterministic spanning tree, gauge its hidden edge variables to I, and retain chord holonomies H_j of fundamental cycles. This change of site gauges is measure-preserving pointwise in U at fixed theta. On the tree-fixed chart, (4) is invariant under simultaneous conjugation H_j→a H_j a^-1 of the remaining hidden chords for fixed theta, since constant hidden site gauge transformations are absorbed in the Haar integration; no output rotations are needed. Thus its **logarithmic** derivative at all H_j=I vanishes in each independent chord tangent: every imaginary quaternion can be conjugated to its negative by a perpendicular unit imaginary quaternion, so any Ad-invariant real linear differential on one chord is zero. Choose least-length geodesics H_j(lambda)=exp(lambda X_j) from I to H_j, with v_j=||X_j||=d(H_j,I) including arbitrary shortest choice at antipode. Put D_gamma=sum_j v_j and M_gamma=1+max_{e in gamma} R_e.

The positive integral (4) on this simultaneous path is exp(log Z(lambda)), Z(lambda)=int exp(A(lambda,g)) dg with A=sum active log residuals. At fixed radii, finite compact integration and C² derivatives justify differentiating under the integral (bounds may depend on the finite radii). Its exact log curvature is

    (log Z)'' = E_lambda A'' + Var_lambda(A'),                          (6)

where E_lambda is the actual normalized positive site gauge density exp(A)/Z, not an independent approximation. Only moving chords contribute to A'. From (5), sup_g |A'|<= C M_gamma D_gamma, sup_g |A''|<=C M_gamma² sum_j v_j². Since Var A'<=E (A')², (6) is bounded in absolute value by C M_gamma² D_gamma². The zero first jet hence gives, uniformly in all component output directions,

    |log L_{gamma,U}−log L_{gamma,I}| <= C M_gamma² D_gamma(U)².        (7)

No product of worst-case inverse densities appears even when r is large. In particular (7) uses the exact positive integrals at every interpolated hidden chord, not a Mayer log with activities of order 1 on bad-radius edges.

For m<N the chord cycle lifts without periodic winding. R134 §3's explicit sorting and plaquette insertion gives each chord angle bounded by the sum of at most m² elementary plaquette angles, with repeated faces allowed, and total D_gamma dominated by at most m³ such angles. The true R84 moment and chord-angle comparison give ||d(U_p,I)||_{L4(mu)}<= C beta^-1/2 uniformly on every plaquette; Minkowski even with repeats yields

    E_mu D_gamma^4 <= C m^12 beta^-2,             m<N.                  (8)

For m>=N do not assume no winding; simply D_gamma<=pi m, E D_gamma^4<=pi^4 m^4. All graph choices are deterministic given gamma, not optimizers depending on U, so (8) is a genuine uniform prior estimate independent of R,A.

For fixed U,R,A and one component gamma, let G=log L_{gamma,U}−log L_{gamma,I}. Both densities are normalized on the direction Haar product. Define F(v)=log int L_{gamma,I} exp(vG). Then F(0)=F(1)=0, F'(1)=D(L_{gamma,U}||L_{gamma,I}), F''(v)=Var_v G under the positive normalized interpolation. Integration by parts gives F'(1)=int_0^1 v Var_v G dv <= (1/2)||G||_infty². This holds for every finite radius, without any reference lower bound uniform in r. By (7),

    D(L_{gamma,U}||L_{gamma,I}) <= C M_gamma^4 D_gamma(U)^4.          (9)

For tree gamma the KL is exactly zero before using (9). The flat orbit is only a fixed output reference under which the whole direction law is positive; we do not approximate the hidden prior by that configuration.

## 3. Uniform connected-set expectation including rare large radii

For the iid noncentral radius distribution, R<=t+sqrt(t)|G| with G~N(0,I_4). For t<=1, p(R)<=8R, so both the activation probability and the weighted activated radius moment obey

    E p(R) <= C sqrt(t),     E[p(R)(1+R)^4] <= C sqrt(t).               (10)

The second follows by expanding R(1+R)^4 and using finite fixed Gaussian moments and t<=1. This includes the large radii with p=1; it is not a truncated probability estimate. For each connected set gamma of m distinct stored links, the event that gamma is a whole active component implies A_e=1 for every e in gamma. The exact weighted probability is bounded, because M_gamma^4<=sum_{e in gamma}(1+R_e)^4 and every (R_e,A_e) pair is independent across e, by

    E_{R,A} [1_{gamma is a component} M_gamma^4]
      <= sum_{e in gamma} E[p(R)(1+R)^4](E p(R))^(m-1)
      <= m (C sqrt(t))^m .                                           (11)

No assumption that component membership itself is iid; we used only a deterministic overcounting event. Given R,A, choosing the product of the component flat-reference densities L_{gamma,I} (and uniform for inactive outputs) provides a normalized positive direction reference. The conditional KL from the actual U likelihood factors and sums over its components by (4), and mean over U bounds the mutual information of the prior orbit with the direction array by the standard decomposition E_U KL(actual_U || reference)=I+KL(actual mixture || reference). The latter additive term is nonnegative. Now average R,A and apply (8),(9),(11), using independence of the *prior* U from R,A. Count connected sets of m through any anchor edge by C_1^m (bounded-degree line graph, encode via a deterministic rooted spanning-tree traversal of length 2(m−1)). At most s C_1^m sets in total irrespective of periodic wrap; this is not a count of unrooted clusters after observing U. Only m>=4 contributes. The bound is

    I(O;J_S(t)) <= C s [beta^-2 sum_{4<=m<N} m^13 (C_2 sqrt(t))^m
                         + sum_{m>=N} m^5 (C_2 sqrt(t))^m].          (12)

Choose fixed t0>0 sufficiently small that C_2 sqrt(t0)<=1/2, then factor the four minimal powers (C_2 sqrt t)^4=O(t²) out of each series. A polynomially weighted geometric sum over all m has uniform constant and the tail m>=N is O(exp(-cN)), uniformly in t<=t0. Thus (12) proves (1). In contrast with R134's high-temperature expansion *conditional on all good radii*, this argument never pays independent KL for every rare bad radius; the high-r link contributes only inside a true occupied component with a cycle. It is not an assertion of pointwise small oscillation of the original all-direction log likelihood. Reveal flags gives an upper bound and loses two powers of t versus R134; take the minimum, not a claimed improvement of t^4 when t shrinks polynomially with a.

## 4. Actual scalar-source consequence and precise boundary

For every deterministic S, use the same prior held-lift actual scalar entropy of R87 and R129, at each selected or per-mass centered original mass. Let q_{r,x} denote the original compressed mark, or use q_c on the gap-matched law with its direct R134 entropy bound, not an exponential-tilt TV transfer. In the actual gauge-averaged observation experiment, the posterior mean of any invariant q equals that obtained from the original unaveraged observations jointly with the hidden orbit. The conditional entropy inequality from R129/R134 and averaging posterior relative entropy (the information) gives

    sum_x Var(E[q_x|J_S(t)]) <= C (beta+1+A_m) s t² (beta^-2+exp(-cN)) + sp.

Uniform bounded conditional-projection variance comparison R87 transfers the statement to the original scalar q_{r,x}; never replace posteriors or unbounded MGF by TV. On the refined selected set A_m=O(beta^(1/3)), for fixed t<=t0 the trace price is C s t²/beta+sp. For the **separately centered** admitted mass average, E A_m=O(beta^(4/3)) gives C s beta^-2/3 t²+sp. R134's stronger t^4 estimate for t<=c/log beta is still retained; (1) provides the new actual constant-time curvature information without claiming a stronger power of a at the extremely early sparse collar physical endpoint. In particular, merely inserting this trace into R87's a^-2 P^-4 physical angular price does not settle the middle. Full collective spatial response and conditional source variance fraction remain unpaid, as do actual physical low spectral tangent, tuned mass, D10 and D06 credit. No route-wide obstruction or new G entry.

Accompanying finite exact checks verify the Bernoulli mixture and actual quaternion Haar first moments on trees and component factoring, exact finite log Hessian variance identity and activated radius weight bound. They do not formalize the analytic information argument, Gaussian tails or prior moment estimates. A separate independent source/math review is requested before release.

**Native author replay receipt (2026-12-10 UTC).** `python -I -B r135_research/verify_orbit_middle135.py` exited zero: 9 immutable source pins; 119 scalar / 128 product mixtures; 6 Haar tree / 24 cycle or zero-first-jet / 6 component fixtures using exact quaternion polynomial cubature; 400 exact normalized log Hessian identities; 10 all-radius whole-component weight fixtures; 168 four-factor tail guards. `cd lean-tools/audit; PATH=../lean-4.36.0-linux/bin:$PATH lake env lean -t0 -DwarningAsError=true ../../r135_research/OrbitMiddle135.lean` exited zero after supplying the explicit finite-sum function in `componentMaxGuard` (implicit function inference initially failed); six finite declarations `flagReconstruction`, `residualBounds`, `finiteProductFlags`, `finiteLogCurvature`, `componentMaxGuard`, `fourActivationFactors` each print only the standard axioms `propext`, `Classical.choice`, `Quot.sound`, no sorryAx. The exact polynomial Haar fixtures use the signed quaternion coordinate design at actual degree ≤3; these are component/derivative algebra checks, not the exponential vMF observation simulated or a formalization of analytic entropy.
