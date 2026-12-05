# Native flowed-chart probability, source complement, and the Pfaffian-zero obstruction

This extends the deterministic nonuniform two-sided ribbon chart, in the same light scaled mass window and with the same original AP seam and separated mass probes. It is a sufficient criterion and an obstruction, not a probability estimate for the Wilson–Majorana law or a score increase.

## Actual gauge variables; no change of law

Let ν be any positive reference law on the actual fine links. Examples are normalized Wilson measure or its |Pf| tilt if the resulting normalization is nonzero. All quantities below are functions of one draw U. Let F(U) be a gauge-equivariant same-history map (e.g. native-lattice flow or coarse variables plus a specified equivariant lift). If F is coarse, its fine-lattice lift must be specified; gauge transformations of U and of the lift must refer to the same fine fibers. On the event H that the adjoint line logs of the lift meet the earlier chart hypotheses, apply the actual ribbon gauge to F(U). In this gauge the original U has edge deviation bounded by b_e=B_e(F(U))+||Ad U_e−Ad F(U)_e||. The last norm is invariant under their common gauge change, and is a measurable reconstruction error, not a model error proxy. The substitution replaces ΔD in the same exact native resolvent identity, so it changes neither mass insertions nor the AP seam. Set b=0 outside H just to define the shell random variables.

For dyadic R=1,2,...,2^J≥N and c on an R-cover with O((N/R)^4) sites, X_R(c)=R^−3 sum b_e for edge representatives in the ball B(c,4R). Choose the maximum metric and a regular torus grid with covering radius at most R. The shell bound
  α(U) ≤ sum_R max_c X_R(c)
follows by assigning distances d to the bin R≤1+d<2R. Each shell at root a is contained in a radius 4R ball at a cover point c, and k=(1+d)^−3≤R^−3 in the bin. Thus for thresholds τ_R>0 with Σ τ_R≤α_*, and arbitrary p_R≥1, the good-chart failure probability obeys
  ν(G^c) ≤ ν(H^c) + Σ_R τ_R^−p_R Σ_c E_ν[X_R(c)^p_R].
This uses correlated shell moments only. Plain uniform first moments need not suffice: α for a spatially constant b is of order Nb in four dimensions. At fixed probe x one can omit the cover and sum the unmaximized dyadic moments, so the good-chart mean T_xy is estimated more cheaply than chart failure. These statements also hold with ν conditional on a blocked history: apply the inequalities inside the conditional law, then integrate over the original history. Merely measuring B on the coarse representative, without its reconstruction error or an exact source pushforward, does not control the original contact. No estimate at β_N=4 log N is asserted for those moments or line-log failures.

## Complement in physical normalization

For a signed Pfaffian law let ν=e^(−S_W)|P|dU/Z_abs, sgn P=s, and q=E_ν s. Assume q≠0. The original ensemble-averaged quenched separated mass contact satisfies the exact decomposition
  E_ν[s H_U]/q − H_0 = (E_ν[s 1_G(H_U−H_0)] + E_ν[s 1_Gc(H_U−H_0)])/q.
Provided the integrals exist, with 1/p+1/p'=1 the sufficient signed margin is
  C E_ν[T_xy 1_G] + ε^(1/p') ||N^6 H_U 1_Gc||_p + |N^6 H_0| ε < c_δ |q|,
where ε=ν(G^c) and −H_0≥c_δN^−6. Mark a precise piece of the physical observable instead of claiming that ε alone suffices. For a polynomial two-source coefficient the bad term has a different exact representation: in the original pure-Wilson positive measure ν_W the marked coefficient is ∂u∂v Pf(M+u A_x+v A_y) at zero multiplied by the unaltered Wilson weight. Bound that polynomial directly in ν_W (or its conditional history law) by Hölder, and retain its physical normalization; this does not require dividing by P at all.

These are genuinely different readouts:
  P_xy=P[(log P)_xy+(P_x/P)(P_y/P)] (away from zeros).
The Hessian of log of the partition function additionally subtracts the product of integrated one-mark means. Thus polynomial complementation is possible for the unquenched connected integrated source via the exact covariance identity, but replacing P(log P)_xy by P_xy would drop the disconnected term. All sign conventions in the repo contact H merely fix whether H equals ±(log P)_xy.

## Local obstruction to using only the missing chart probability

At a smooth simple zero of real P, assume the two one-mark derivatives P_x,P_y are nonzero there. Use the implicit-function theorem to set t=P locally and patch coordinates w of the zero surface. The Wilson–Haar measure in a regular interior chart has positive smooth volume density. Since P_xy is bounded, the identity above gives
  P(log |P|)_xy=P_xy−P_x P_y/t.
If the chart complement includes a full patch on either side (the good chart has an invertible native AP operator), its absolute native contact contribution is infinite locally: the |Pf|-tilted L¹ integral of |(log |P|)_xy| contains ∫_0^η dt/t. For any p≥1 it is not L^p there. The obstruction actually applies without assuming an entire complement patch in advance: for fixed finite N the deterministic bounds give a finite uniform contact bound on G; a sufficiently thin patch exhibiting the pole is disjoint from G. Signed principal-value cancellation, if prescribed, is not absolute integrability and cannot justify Hölder. The exact matrix fixture M=(t+u+v)J⊕J with J=[[0,1],[-1,0]] gives P=t+u+v, P_xy=0 and P(log |P|)_xy=−1/t. The fixture is not an assertion that physical SU(2) adjoint Wilson–Majorana has such zeros or that its localized mass insertions meet the transverse derivatives hypothesis. One must establish a uniform gap, sufficient zero multiplicity or physical numerator vanishing, or change to the correct polynomial/covariance observable where appropriate.

Open: actual joint flow/ribbon and reconstruction moments, sign normalization q, a native complement estimate on original same-history source scales, and connection to the actual tuned trajectory. The heavy native Ward endpoint is not addressed.