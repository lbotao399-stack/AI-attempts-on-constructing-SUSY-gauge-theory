# R154: weak fermionic dependence on the actual extensively editable Wilson mesh

D06 Issue #300 / PR #303, original Wilson–Majorana, human Renko6626, native Dot mathematical analysis; no Codex. Work input 395430579e27ec68935975a23ded3dedcdd1e9de, acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2, main e0db2ff6877dbcad0645d7fe72ad54e410580f7c. Keep the same strict real homogeneous subpole masses, even all-AP tori, β=4 log N and R134 smooth positive comparison `μ_c` to the original signed normalized integrated fixed-degree observables. Scope: actual sparse conditional laws, not a rotation or mixing theorem. Inputs in this scope: `clip_entropy134.md` 910b34a068585baa255d1135b4571d86ac7204f4 §§1,3; `collective134.md` 97ad7d945335f44be0571344c4142ff9559f9e96; `source_gradient_star_fisher.md` 98b5ef7e340a7f5c198826b85fdb7cfef160d4d8 §2; `center_quotient_covariant_transport.md` cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9 §§1–2; `patch_mesh153.md` 45f31d74ee7f00ca84511ad493a2156c4ccb9a44 §1. These are same-route Wilson operators and weights, not the overlap donor.

**Result.** Let S be a deterministic roster of stored links with at most one S-link in any elementary plaquette. Retain the actual exterior Y of S and compare the true conditional to the explicit product of *fundamental Wilson gauge* single-link conditionals at that same Y. For **every** deterministic $T\subseteq S$, uniformly at the above homogeneous masses, their marginal relative entropy averaged over the true Y is
$$
  \mathbb E_Y D(P_{Y,T}\Vert \nu_{Y,T})\le C|T|(\beta^{-17/16}+e^{-\kappa\beta})+|T|\mathrm{sp},
  \qquad \kappa=675/128.
\tag{1}
$$
Here sp means smaller than every fixed power of N inverse. It also bounds expected total correlation on T; expected TV is at most the square root of half the right-hand side. The new comparison does not require separating S-links by the fermion read radius or by the R153 conditional mixing distance. On the R153 denser gap-only mesh, $|S|\asymp N^4/\beta^3$, the full conditional entropy per editable link is $O(\beta^{-17/16})$ and per fine site is $O(\beta^{-65/16})$; its full joint TV need not be small. Subsets $|T|=o(\beta^{17/16})$ have small expected TV, independent of how large the editable mesh is. This is a conditional comparison with the *same held exterior*, never removal of all adjoint matter in the model.

## 1. A one-link spherical Poincaré estimate, with proof

A fundamental link is a unit quaternion $u\in S^3$ with normalized SU(2) Haar. The Wilson gauge part on S is exactly a sum of one-link linear potentials `β ⟨B_e(y),u_e⟩` plus an exterior constant. Each oriented plaquette linearizes in its one edited variable (also when the edge appears with inverse). Thus $B_e$ is the sum of six unit quaternions (real-linear orientation conventions absorbed), depends only on Y, and $|B_e|\le6$. The product reference `ν_y` has each one-link density proportional to `exp(λ cos θ)` relative to Haar with `λ=β||B_e||`, $\theta$ the spherical angle to its mode (arbitrary mode at λ=0). No gauge fixing: the mode and density transform covariantly under the actual endpoint gauges. Haar product factors on distinct links, not on physical plaquettes.

For every λ≥0 this density has spherical Poincaré constant `C/(1+λ)`. Here is a proof not relying on global convexity of the tilted sphere. For λ≤16, use the finite uniform density ratio to the standard round S³ Poincaré inequality. For λ>16, let `p(θ) ∝ sin²θ exp(λ cosθ)`, $\theta\in[0,\pi]$; the remaining angle has independent uniform law on S². With `θ0=4/√λ≤1`, on `0<θ≤θ0`, using increasing sin on [0,1] and `1−cosθ≤θ²/2`,
$$
   \int_0^\theta p(t)dt/p(\theta)\le e^8\theta\le C/\sqrt\lambda.
$$
On `θ0≤θ≤π/2`, `(log p)'=2 cotθ−λ sinθ≤2/θ−(2/π)λθ≤−c√λ`. On `π/2≤θ<π` the same upper bound follows from either `sinθ≥λ^{-1/2}` or `−cotθ=|cosθ|/sinθ≥c√λ`. Hence the opposite tail/p ratio on `[θ0,π)` is ≤`C/√λ`. In particular the smaller tail/p ratio has that bound everywhere. Split at the median θ_* of the radial distribution and put `g(θ)=f(θ)−f(θ_*)`. On the right integrate `g²` against p by parts with the survival tail, and on the left with the lower tail. The boundary terms vanish (g(θ_*)=0; the endpoint tails vanish for smooth f). Cauchy gives `E g²≤(2C/√λ)(E g² E|g'|²)^{1/2}`; this proves the radial variance inequality.

To recover the angular energy with the same λ gain, take $A=\{\theta\le1/\sqrt\lambda\}$, which has probability at least a positive numerical constant. The numerator for A is at least $c e^\lambda\lambda^{-3/2}$ by $\sin\theta\ge2\theta/\pi$ and $1-\cos\theta\le\theta^2/2$; the full denominator is at most $C e^\lambda\lambda^{-3/2}$ by $\sin\theta\le\theta$ and $1-\cos\theta\ge2\theta^2/\pi^2$. At each fixed S² angle `ω`, use `b(ω)=E[f(θ,ω)|A]`. The square error `E_θ|f(θ,ω)−b(ω)|²≤(1+1/P(A)) Var_θ(f)` by Jensen. Ordinary S² Poincaré and Jensen bound `Var_ω b≤C E[1_A |∇_ω f|²]`. On A use `|∇_ω f|²≤sin²θ |∇_{S³}f|²≤λ^{-1}|∇_{S³}f|²`. Variance of the sum with a factor two now gives the claimed estimate. Smooth functions suffice below. This is not a Hessian lower bound at the antipode.

## 2. Entropy with all actual other editable links still present

Fix y and all S coordinates except e, so the actual conditional law of e is $dν_{e,1}$, where $dν_{e,t}\propto\exp(t F_e)dν_e$ and $F_e(u)$ is exactly the full R134 Majorana polynomial log at this configuration, viewed as a function of one link. R134 §1 bounds its spherical gradient uniformly by C on all fields (fixed conversion of Lie normalizations). Therefore its oscillation is ≤πC and for `0≤t≤1` all ratios ν_{e,t}/ν_e and ν_e/ν_{e,1} are bounded by fixed constants. With $K(t)=\log\int e^{tF_e}dν_e$, the exact one-site relative entropy is
$$
   D(ν_{e,1}\Vert ν_e)=K'(1)-K(1)=\int_0^1t\operatorname{Var}_{ν_{e,t}} F_e\,dt.
$$
Take the ν_e center in the variance, apply the spherical bound, and compare the gradient integral back to ν_{e,1}; this yields
$$
 D(ν_{e,1}\Vert ν_e)\le C(1+\beta\lVert B_e(y)\rVert)^{-1}
                              E_{ν_{e,1}}|\nabla_eF_c|^2.                 \tag{2}
$$
This is not a perturbative expansion of the full many-link determinant and does not discard loops meeting two edited links. It also gives uniform $C|T|/\beta$ on fixed exteriors with all indicated staple lengths ≥3/8 and on fixed real profiles satisfying the R134 all-field mark bound (before using the homogeneous annealed gain).

At fixed y, use the entropy chain rule on T relative to `ν_{y,T}=∏_{e∈T}ν_e`. The true law of e given earlier coordinates in T is a mixture of the full one-site conditionals given all other S links. Convexity of D(·‖ν_e) and the true tower give
$$
 D(P_{y,T}\Vertν_{y,T})\le\sum_{e\in T} E_{P_y} D(P_{e\mid y,S\setminus e}\Vertν_e).
$$
No conditional independence assumption is used for the original determinant. $D(P_{y,T}\Vertν_{y,T})$ equals its total correlation $D(P_{y,T}\Vert\prod_eP_{y,e})$ plus the sum of marginal $D(P_{y,e}\Vertν_e)$; both terms nonnegative.

## 3. Actual annealed rate and precise original-fiber scope

For any sampled actual field $|B_e(Y)|\ge\sum_{p\ni e}c_p$. If all six half traces exceed 1/16 then $|B_e(Y)|>3/8$. In fact the bad-staple event $|B_e(Y)|<3/8$ implies the sum of all six actual fundamental Wilson defects is at least $6-3/8=45/8$ at every variable orientation. R84 §1's fixed-cluster exponential moment with stiffness fraction $15/16$, on this six-plaquette box, yields rate $\kappa=(15/16)(45/8)=675/128$ by Markov. The bound transfers to μ_c by the common superpoly comparison with μ_r for bounded indicators, giving `P(||B_e(Y)||<3/8)≤C exp(−κβ)+sp`. This needs no union over the mesh. Each good-staple contribution to the Y-average of (2) is at most $C\beta^{-1}E_{μ_c}|\nabla_e F_c|^2$. Each remaining contribution is bounded by the R134 uniform mark C² times the bad-staple probability.

The actual homogeneous bound $E_{μ_c}|\nabla_e F_c|^2\le C\beta^{-1/16}+\mathrm{sp}$ is precisely R83 (2) applied on its common good set, not a flat approximation of the density. To transfer: μ_c and the old compressed μ_r compare in total variation at base mass since both match the signed law and its common good reduction; the fixed-degree bounded tests used here include the squared force of either polynomial (old global bound polynomial β). On the good gap event the R134 cutoff derivative is the true inverse on every eigenvalue plus superpoly C¹ approximation error; the R82/R83 same-good original inverse jet comparison for μ_r is also sp. Each link derivative has two endpoint fibers, so no global trace amplification. Off the event the mark bounds and the sp error absorb the exceptional part; no log derivative of the Pfaffian at a zero is used. Substitution proves (1), including the exact exponent $1+1/16=17/16$.

If the geometry actually also obeys R153's local edit count on β-sized cutoff supports (in particular the regular `β^{3/4}` separated single-link grid), each **good** held complement in R153 has the entire original unlifted oriented Pfaffian strictly positive and gapped. Both original and proxy have uniform conditional ratio $e^{\pm\epsilon_N}$ there with sp $\epsilon_N$, preserved under any such marginal. For fixed y and T, put $Q=P_{y,T}$ and $R=dP^{orig}_{y,T}/dQ$. Then $D(P^{orig}\Vertν)\le\epsilon_N+D(Q\Vertν)+(e^{\epsilon_N}-1)[D(Q\Vertν)+2/e]$, by $E_Q|\log(dQ/dν)|\le D(Q\Vertν)+2/e$. Thus the same bound (1) holds when comparing original conditional laws integrated over the **good** positive exterior reference, with sp error, and (as in R153) only undivided original jets can be used on the paid bad complement. The step does not define KL or TV of a normalized signed conditional on bad exteriors. No direct transfer of an inhomogeneously tilted physical mass distribution is claimed.

These results are actual conditional approximate independence in an extensive, not fermion-range-separated mask. They do not bound `Cov(E[F_x|Y], E[F_z|Y])`, annular frame-matched transport, arbitrary dense gauge changes, intermediate angular contrast, or E14 contact-weighted exterior prediction. The full-mesh version is a per-link entropy rate, **not** small TV on the whole mesh, not a Dobrushin/mixing theorem, and not D06 closure. Lean finite algebra and exact checks below are distinct from the analytic spherical estimate, Wilson field probabilities, and continuum bounds.
