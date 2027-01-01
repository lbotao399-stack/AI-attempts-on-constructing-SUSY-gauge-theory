# Actual ordinary nonlinear curvature innovation: exact first-order curl/radial and degenerate higher chaos (Dec31)

Refines previous actual full nonlinear centered k curvature innovation. Same actual predictable Q and true independent central SU2 E per literal positive bond, no weak/noise restriction for exact subset algebra. Distinct four positive bonds per plaquette assumed (actual large admitted periods). All means conditional on physical prior history and Q.

Write c=c_t=E q0(E), X_b=E_b−cI (centered quaternion). For reversed bond E_b^-1, use cI+overline{X_b} (quaternion conjugation linear orthogonal). For each actual q, ordered relative product U_q=(Π_{i=1}^4 Ad(P_i) E_{b_i}^{σ_i}) Q_q, where P_i exact predictable Q prefixes and each b_i occurs once. Expand the product by all subsets S of its four actual bond positions choosing X instead of cI. Thus
 k(U_q)−c^4 k(Q_q)=Σ_{|S|=1}Y_{q,S}+Σ_{|S|≥2}Y_{q,S}
 with Y_{q,S}=c^{4−|S|} k((ordered product of transported X_b^σ for b in S) Q_q).
Each nonempty subset term is multilinear in distinct independent centered X, hence conditionally mean zero. Its conditional expectation given any proper subset of its own bonds is zero, and different subsets globally orthogonal in L² if their literal bond sets differ (integrate a unique centered factor, noncommuting product remains linear). This is exact finite Hoeffding decomposition, not perturbation truncation.

## 1. Exact first-order actual covariant curl and radial

Write k_b=Im E_b, s_b=q0(E_b)−c. For each face define B_Q(v)=k(v Q_q) for imaginary quaternion v; explicitly B_Q(v)=q0(Q_q) v+v×k(Q_q). The first-order sum is
 Y_q^(1)=c³ [B_Q((L_Q k)_q)+k(Q_q) Σ_{b∈∂q} s_b].
Here L_Q is exactly previous actual relative linear curl, since transport of signed imaginary factor equals the literal four Q-prefix terms; scalar radial sign same on reverse. This is true for arbitrary Q. For weak predictor cap η, B_Q=I+Oη, L_Q=d_Q+(I−Ad Q_q)(T_j k_i+k_j), and radial coefficient k(Q_q)=Oη. Thus genuine leading centered covariant curl plus Oη local k correction and radial centered field. E k_b has exact isotropic covariance, E s_b²≤C/t² from actual radial moment (1−q0)²; cross radial/im imaginary zero by central symmetry. No stochastic reference change.

## 2. Higher chaos exact degeneracy and covariance

Let R_q=Σ_{|S|≥2}Y_{q,S}. Conditional on any single positive noise bond, E[R_q|E_b,Q]=0 (also if not incident). Thus R orthogonal to ALL first-order terms in any faces and every arbitrary square-integrable single-bond function. Since ||X_b||² expectation=1−c²≤C/t and quaternion norm multiplicative, each subset squared norm bound c^{2(4−|S|)}(1−c²)^|S|. Different literal subsets orthogonal, so E||R_q||²≤C/t². Distinct faces sharing ≤1 bond have exact zero cross covariance of R, using unique factor integration. On ordinary large periodic mesh distinct elementary faces indeed share at most one edge; if a tiny periodic identification permits more, finite incidence still gives covariance operator≤C/t² (and do not claim diagonal).

Flat Q=I exact covariance: let a_t scalar E Ad_E=a_t I. Trace Ad E=3−4|k(E)|², so component variance of k_b=(1−a_t)/4. Independent central product of four E or inverses has adjoint mean a_t^4 I, so component variance k(face)=(1−a_t^4)/4. First-order is c³ ordinary signed lattice curl d k, covariance c^6(1−a_t)/4 d d*. On large mesh remainder covariance diagonal per component equal [(1−a_t^4)−4c^6(1−a_t)]/4, nonnegative by orthogonal decomposition and O(t^-2) by subset bound. Rotational covariance makes all color components isotropic. This is exact actual nonlinear noise covariance, not just leading weak Gaussian.

## 3. Conditional packet higher-chaos subexponential price

Previous full centered quaternion MGF gives ψ2 norm of each component X_b ≤C/√t, hence norm ψ2 ≤C/√t in fixed dimension4 (union bound). Product of two such norms has ψ1≤C/t by elementary moment Hölder: (E|XY|^p)^{1/p}≤(E|X|^{2p})^{1/2p}(E|Y|^{2p})^{1/2p}≤Cp/t. Any further X factors bounded by2, so R_q has ψ1≤C/t. Each R_q centered by degeneration. Thus for real color tests h_q, scalar 〈h_q,R_q〉 has centered MGF ≤exp(Cλ²||h_q||²/t²) when |λ| ||h_q||≤c t (expand series, first moment zero; pth moments C^p p^p/t^p).

Color actual face dependency graph with bounded number K of colors (each q four bonds, each b ≤6 incident faces; degree≤20 before degeneracies). On each color faces have disjoint literal noise bonds and R independent conditional on Q. Apply Hölder across K colors, then independent scalar MGF within each:
 E exp(λ Σ_q〈h_q,R_q〉 | Q)≤ exp(C λ²/t² Σ_q||h_q||²)
for |λ| sup_q||h_q||≤c t, constants depend dimension only. This is a centered conditional full higher-order innovation bound with variance scale t^-2 and explicit MGF radius; no weak/noise good event.

At physical precision t_s increasing roughly linearly in ultraviolet scale, ∑ t_s^-2 finite. This is a useful true higher-chaos donor if chronological test transports are predictable or genuine future adaptation controlled; it does not alone justify summing through future covariant row phases depending on older noise. Likewise unmarked actual predictor nonlinear curvature births not included. No all-history physical U1 score.