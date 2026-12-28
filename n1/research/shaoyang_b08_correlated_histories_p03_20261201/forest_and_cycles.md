# Shared exterior: exact forest cancellation and cycle estimates on the original law

Author: ChatGPT, GPT-6 Astra Pro, collaborator /root/covariance_bound under Guo Shaoyang's P03 task, with the
constant-alignment refinement and sharper degree application by /root.
The separate review is in independent_review.md.

Inputs: PR #245, `6e08bd5efbb9995ed377675402aa3961b269e509`, in particular `n1/research/shaoyang_b08_denominator_20261201/correlated_history.md` and its `inputs/two_history.md`, `inputs/original_condition.md`, and `inputs/cut_rate.md`. The latter is pinned to PR #223, `c9db87beb60f435f279905616445aeb4fd897132`. All fermion observables below are the complete original Berezin polynomials; no inverse Wilson matrix or fieldwise division is introduced.

## 1. Exact domains, amplitudes, and physical normalization

Take the original N^4 Wilson lattice, periodic gauge fields, spatially periodic and temporally antiperiodic Majorana field, N>=6 divisible by three. Write A(U)=sum_p[1-tr_2 U_p/2] and beta=4/g^2. Let q(dU)=exp[-beta A(U)]dU/Zg, the positive gauge-only probability. The original physical partition is Z, not Zg. Put a_i=widehat c_i(U), b_i=widehat tau_i(U), exactly as in the input, and c=c_2(N/3)>0. For a fixed (N,m,beta), define normalized gauge functions

    f_i = [Zg/(Z c)] a_i,    g_i = [Zg/(Z c)] b_i.

Thus their means are c_i/c and tau_i/c. The original normalized determinant d=delta/c^2 is

    d = E_q f_1 E_q g_2 - E_q f_2 E_q g_1.

Let H be a fixed set of original edges, the shared exterior. For F_i=E_q(f_i|U_H), G_i=E_q(g_i|U_H), the shared-exterior expression and its exact correction are

    d = E(F_1 G_2-F_2 G_1) - Cov(F_1,G_2)+Cov(F_2,G_1).    (1)

Cov is the bilinear covariance for possibly complex functions. The normalizations above are constants in U, so there is no discarded Zg/Z factor. Equation (1) and the graph statements below hold at every finite regulator whenever the original c and Z are nonzero. Uniform comparisons with PR #223 use its same forest mass interval, not a new interval.

## 2. Gauge invariance of every full coefficient

Every a_i and b_i is invariant under the full original vertex gauge group. The Wilson operator transforms covariantly. The adjoint color transformations at each vertex belong to SO(3), and their copies on all spinor slots have determinant one, so the oriented Berezin measure has Jacobian one. The clover transforms in the same adjoint representation as lambda, and each original contraction F^a lambda^a is a color singlet. Every timeslice sum and time difference in the sinks is therefore a gauge-invariant spinor. The external spinor readout ell_i is unchanged by color transformations. The antiperiodic seam sign is a scalar commuting with all these periodic vertex transformations. In particular the invariance holds before gauge integration and for each complex coefficient, including Wilson-kernel strata.

## 3. Exact reduction of the shared exterior to its cycles

Consider the graph with edge set H and its incident vertices. Choose a rooted spanning forest T in H, one root per component. Write r=|H|-|V_H|+k(H)=|H\T|. For given tree link values t=U_T, choose vertex transformations recursively, with transformation one at each root, to set every tree link to identity. Let K_e be the transformed value of each chord e in H\T. These K_e are the fundamental cycle holonomies based using the chosen tree. Residual root transformations simultaneously conjugate the K variables in each component; no quotient by this conjugation is necessary in the following formulas.

The map from exterior coordinates h to (t,K) preserves product Haar measure: condition on t, then every chord is multiplied on its left and right by fixed SU(2) matrices. Apply the same vertex transformation to all remaining original links. This is again a Haar-preserving change of variables, with h fixed. Gauge invariance of the action and full amplitudes gives

    Q_H(h)=integral exp(-beta A(h,x)) dx = Q_H(1,K),
    E_q(f_i|h)=F_i(K),       E_q(g_i|h)=G_i(K).

Consequently the exact exterior marginal in these coordinates is

    nu_H(dt,dK) = dHaar_T(t) nu_K(dK),
    nu_K(dK) = Q_H(1,K)dHaar(K)/Zg.                       (2)

The covariance in (1) is exactly the covariance over nu_K. This is the full correlated Wilson gauge integral; no plaquette independence is used.

If H is a forest, r=0, so every F_i and G_i is constant. Both covariance terms in (1) vanish exactly, for all beta and every allowed mass. In fact the same holds for any two gauge-invariant integrable observables: their conditional laws do not depend on a shared forest. The construction shares gauge coordinates only and leaves the two replicas independent on gauge-orbit observables. This exact zero is therefore not a new B08 determinant margin, and it does not permit replacing a cyclic exterior by a forest while keeping an alleged correlated physical advantage.

## 4. Quantitative cycle bound on the actual conditional law

Assume r>=1. Let p_H be the number of distinct original plaquettes containing at least one chosen chord. On the original four-dimensional torus each link meets six plaquettes, so p_H<=6r. In the canonical tree gauge T=1, two choices K and K' change only these chord links. For each fixed remaining field x, each plaquette action lies in [0,2]; therefore

    |A(1,K,x)-A(1,K',x)| <= 2 p_H.

Integrating the pointwise exponential comparison over the same x shows

    sup_K rho(K)/inf_K rho(K) <= exp(2 beta p_H),
    rho(K)=Q_H(1,K)/Zg.                                  (3)

This is an oscillation of the actual marginalized density, not an assumed product law. The product-Haar Poincare constant for original generators T_a=-i sigma_a/2 is 4/3, independent of r (first nonconstant SU(2) Casimir is 3/4). Comparing its density with (3), for every complex smooth F,

    Var_nu F <= C_H D(F),
    C_H=(4/3) exp(2 beta p_H) <= (4/3) exp(12 beta r),
    D(F)=E_nu sum_{e in H\T,a=1,2,3}|X_e^a F|^2.         (4)

For completeness, Var_nu F is the infimum over complex constants z of E_nu|F-z|^2. Use the Haar mean as a comparison, bound the density above, apply Haar Poincare, then bound the density below in the Dirichlet form. This proves (4) with one density-ratio factor, not its square.

Combining (4) with complex Cauchy-Schwarz gives individual and total bounds

    |Cov(F_i,G_j)| <= C_H sqrt[D(F_i)D(G_j)],
    |Cov(F_1,G_2)-Cov(F_2,G_1)|
      <= C_H (sqrt[D(F_1)D(G_2)]+sqrt[D(F_2)D(G_1)]).      (5)

These are genuine quantitative bounds on the two covariance terms of the original B08 amplitudes. Their right sides still contain actual source derivative energies that have not been evaluated here.

### 4.1 A stronger bound for the signed difference

This refinement is by the coordinating author, /root. Put F=(F_1,F_2),
G=(G_1,G_2) and define the complete complex Dirichlet pairings

\[
 D_F=\sum_iD(F_i),\qquad D_G=\sum_iD(G_i),\qquad
 J_{FG}=\mathbb E_{\nu_K}\sum_{i,e,a}
              \overline{X_e^aF_i}\,X_e^aG_i .
\]

Bilinear covariance is symmetric in its arguments. Therefore, for every
complex scalar lambda constant in K,

\[
 C(F,G):=\operatorname{Cov}(F_1,G_2)-\operatorname{Cov}(F_2,G_1)
         =C(F,G-\lambda F).
\]

The centered two-vector Cauchy--Schwarz inequality, followed by (4), gives

\[
 |C(F,G)|\le C_H\sqrt{D_F D_{G-\lambda F}}.
\]

If D_F>0, minimizing over lambda=J_FG/D_F proves

\[
 \boxed{|C(F,G)|\le C_H\Gamma_H,\qquad
 \Gamma_H=\sqrt{D_FD_G-|J_{FG}|^2}.}                     \tag{5a}
\]

The expression under the root is nonnegative by Dirichlet
Cauchy--Schwarz. If D_F=0, F is constant under the positive smooth
cycle density and C(F,G)=0. The minimization keeps the actual
antisymmetric cancellation between the two covariances. It is an
upper bound on their difference, not a determinant lower bound.

The scalar may depend on the fixed N,m,beta; it may not depend on K.
For the negative control F=(1,h), G=hF with a centered scalar h,
C(F,G)=-Var(h), even though F and G are pointwise parallel. At one
Haar SU(2) holonomy h=tr(U)/2, the answer is -1/4. Dropping the
derivative of a K-dependent lambda would therefore give a false zero.

Equation (5a) is a Gram of complete cycle derivatives under the
auxiliary gauge-only probability. It is different from the positive
physical-current Gram in #245. No small value of Gamma_H is assumed
or established by current Gram positivity.

## 5. The derivative of the conditional law is retained

Let q_K(dx) be the exact conditional density of the remaining original links at T=1 and K. All differentiated integrals are over a finite compact space. For a complete normalized source f, direct differentiation under the integral gives

    X_e^a E(f|K) = E(X_e^a f|K)
                  - beta Cov(f,X_e^a A|K).               (6)

Thus differentiating f alone would be wrong. Every original plaquette containing e contributes at most 1/2 to |X_e^a A|: after cyclically moving the insertion this is |tr(T_a V)/2|<=1/2 for V in SU(2). There are six plaquettes, hence |X_e^a A|<=3. The derivative of the full f is polynomial; no D_W^{-1} is used.

Define

    E_H(f)=E_q sum_{e in H\T,a}|X_e^a f|^2,
    V_H(f)=E_q |f-E(f|U_H)|^2.

The sum over all three color generators is gauge invariant, so these expressions equal their values in the canonical tree coordinates. Jensen and conditional Cauchy-Schwarz in (6), followed by Minkowski in L2, give

    sqrt[D(E(f|K))] <= sqrt[E_H(f)] + beta sqrt[27 r V_H(f)],
    D(E(f|K)) <= 2 E_H(f)+54 beta^2 r V_H(f).              (7)

The factor 27 is 3r generators times the upper bound 9 for Var(X_e^a A|K). Equation (7) retains the dependence of the actual conditional law and remains valid for complex f. The same estimates apply separately to all four original f_i,g_i.

### 5.1 Removing derivatives while keeping the actual second moments

The pinned inputs/local_pfaffian_sublevels.md proves that every complete
fixed-coordinate Pfaffian minor has degree at most two in each adjoint
link R_e. Its proof uses the rank-two Wilson spin projector and the
exterior powers of the two resulting SO(3) copies, retaining all minors.
Thus these coefficients are even quaternion polynomials of degree at
most four per link.

Each complete original clover row is degree at most one in any fixed
original link. Both rows remain in a_i and b_i; the time difference,
spin traces and sums do not increase the maximum degree. Consequently
every f_i,g_i has quaternion degree at most six separately in each link.
This statement concerns the actual two-gluino current coefficients,
not an arbitrary higher-source insertion.

For a polynomial of degree at most six on Haar SU(2), the largest
Casimir in its harmonic decomposition is 6(6+2)/4=12. Conditional
on all other links, the actual gauge-only q density has ratio at
most exp(12 beta). Haar spectral decomposition and density comparison
therefore give

\[
 E_H(f)\le12r\,e^{12\beta}\mathbb E_q|f|^2 .
\tag{7a}
\]

Combining with V_H(f)<=E_q|f|^2 in (7) yields the explicit bound

\[
 \boxed{D(\mathbb E(f\mid K))
 \le r\left(\sqrt{12}\,e^{6\beta}+\sqrt{27}\,\beta\right)^2
       \mathbb E_q|f|^2 .}
\tag{7b}
\]

This is uniform in the actual mass window with every source retained.
It does not make the right side small: the q second moment of a full
normalized Berezin coefficient is a same-gauge, unsewn two-replica
quantity. The positive sewn-current norm in #223 is not this moment.
Equation (7b) is therefore an explicit quantitative reduction of the
remaining input, not its evaluation.

## 6. Comparison with the actual -5/2 truncation rate

Let S_N=N log N and beta=4 log N, as in K0=1. Equation (5) has coefficient at most (4/3)N^(8 p_H), in particular (4/3)N^(48r). Set

    E_N(m)=min(Gamma_H, sqrt[D(F_1)D(G_2)]+sqrt[D(F_2)D(G_1)]).

If, on exactly the PR #223 forest mass interval J_N,

    limsup_N sup_{m in J_N} log E_N(m)/S_N <= -rho,
    limsup_N p_H/N <= lambda,

then (5) proves

    limsup_N sup_m log |Cov(F_1,G_2)-Cov(F_2,G_1)|/S_N
       <= -rho+8 lambda.                                 (8)

The coarser chord count gives -rho+48 kappa when limsup r/N<=kappa. Hence an actual energy supplier with rho>5/2+8 lambda (or >5/2+48 kappa) makes the covariance allowance smaller than the scale exp[-(5/2-o(1))S_N] of the retained-tail error. To preserve a claimed retained determinant margin of rate alpha, the corresponding requirement is rho>alpha+8 lambda. For r=o(N), the comparison coefficient has zero rate at speed S_N, but it supplies no negative rate on its own. For an extensive exterior with r of order N^4 this comparison can cost order N^4 log N.

No source-energy decay of this strength has been proved here. PR #223 controls an omitted part of an independently integrated two-history expression. It does not state an estimate for E_N or for these shared-cycle covariances. Also its -5/2 assertion is an asymptotic upper error rate without a numerical onset. Equation (8) supplies no finite numerical acceptance test by itself.

## 7. Original gauge-law negative control for a shared cycle

Suppose H contains a simple original loop C and put W_C=tr(U_C)/2. W_C is gauge invariant and measurable in the exterior. Select one edge e of C, traversed once, and condition all other original links. The conditional q density for this one link is proportional to exp(-beta A_e(u)). Only six plaquettes depend on u, so its oscillation is at most 12 beta. Haar bi-invariance reduces W_C to the first coordinate of a Haar unit quaternion. Thus its Haar mean is 0 and Haar variance is 1/4.

For every real z, comparison of the normalized one-link density with Haar gives

    E_q[(W_C-z)^2 | U_{e^c}] >= exp(-12 beta) E_Haar[(W_C-z)^2].

Take the infimum over z and apply total variance:

    Var_q W_C >= (1/4) exp(-12 beta) = (1/4) N^-48.        (9)

This holds on the actual original N^4 Wilson gauge law, for all N>=6 at beta=4 log N, with no small-volume approximation. Under shared-exterior sampling, the covariance of W_C in the two histories equals Var_q W_C, since its conditional expectation is W_C itself. The lower bound has zero S_N logarithmic rate and is asymptotically much larger than exp[-(5/2-o(1))S_N]. Therefore positivity, gauge invariance, and the fact of sharing an exterior do not force all shared-cycle covariances below the actual truncation scale. W_C is not a B08 Berezin amplitude: (9) does not claim that the specific correction in (1) is nonzero, nor that its two signed terms fail to cancel.

## 8. The same obstruction on the actual positive-mass Majorana marginal

This extension uses PR #245's inherited `n1/research/stage35_20261124/currents/positive_mass_contact.md` at the same commit `6e08bd5efbb9995ed377675402aa3961b269e509`, Git blob `80ff6b6517f5e697022eba4751a2b6769a8e8566`, section 1. It proves the original oriented Pfaffian is nonnegative for 0<=m<=1/2592 and Z>0. No positive physical measure is asserted at negative mass.

Let mu_m(dU)=Z^-1 exp(-beta A(U)) Pf(C D_W(m;U))/Pf(C) dU on this nonnegative mass interval. Conditional on all but one original link e, its Pfaffian p(u) is a nonnegative polynomial of degree at most 24 in the four quaternion entries of u. Indeed e affects only the 12 spin-color slots at each of its two endpoints. A Pfaffian matching uses at most 12 affected entries, each quadratic in u through Ad(u). The same degree 24 is independently recorded in `n1/research/wilson_local_gauge_marginal/README.md` section 5, Git blob `8393ae439dccc08b75f87427447bc717fb9dd9af` at the same pin. The conditional polynomial may be identically zero only on an exterior of zero mu_m marginal mass; omit those null exteriors when forming a conditional probability.

The stronger actual degree theorem in inputs/local_pfaffian_sublevels.md,
also used in (7a), reduces p to an even quaternion polynomial of degree
at most four. The corresponding rotation-invariant space on S^3 has
harmonic degrees 0,2,4 and dimension

    D_even4=1^2+3^2+5^2=35.

For normalized Haar on S^3 its reproducing kernel has constant diagonal
35 and absolute value at most 35, by Cauchy--Schwarz. Reproduction and
p>=0 therefore give

    sup p <= 35 integral p.

The normalized p-law has density at most 35 relative to Haar.
The first quaternion coordinate t has Haar density
(2/pi)sqrt(1-t^2)<=1. For every real z, with h=1/(4*35),

    Prob_p(|t-z|<=h) <= 2h*35 = 1/2,
    E_p[(t-z)^2] >= h^2/2 = 1/(32*35^2).

This sharper source-dependent degree theorem is retained in the
manifest. The elementary degree-24 argument above would independently
give the weaker constant 1/(32*5525^2); no degree reduction is inferred
from finite examples.

For W_C, multiplication by the fixed product of the other loop links is an orthogonal quaternion rotation, preserving Haar and the polynomial degree. Comparing the Wilson one-link weight as before, taking the infimum over z, then using total variance, proves

    Var_mu_m W_C >= exp(-12 beta)/(32*35^2)
                 = N^-48/39200.                           (10)

Equation (10) is uniform for 0<=m<=1/2592, the positive part of the same PR #223 interval, on the original full interacting Majorana vacuum marginal. It is a theorem about this loop, not about the B08 determinant and not about the negative-mass tuning trajectory. It provides an original physical-measure negative control to any claim of a universal exp[-(5/2-o(1))N log N] suppression of shared-cycle covariance.

## What this contributes and what remains

The exact graph reduction and zero forest covariance are unconditional on the actual original gauge-only law. The cycle Poincare bound is unconditional and includes all conditional-law derivatives; its usefulness depends on the still-uncomputed full-source energies. Equations (9) and (10) prove that cycle covariance suppression cannot follow from generic positivity or gauge invariance alone, using actual original measures instead of a finite proxy. None of these results supplies a same-mass lower bound on the corrected B08 determinant. The next numerical or analytic supplier must control the actual derivative energies in (5)-(7), or the signed difference in (1), while retaining the original normalization and common mass interval.
