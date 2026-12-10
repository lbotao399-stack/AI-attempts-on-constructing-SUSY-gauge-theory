# R128: exact all-field local gauge Ward decomposition into a cubic cube residue, a gradient product, and explicit divergences

D06 Issue #300 / evidence PR #303, original Wilson–Majorana only, Renko6626, native Dot root author, independent review requested, no Codex. Input 85fe1aad3cef516021f3c8bfdd5eda1a0b3ecc09, frozen D06 496b64b7c802cf87e13431a8b22630ea45a352a2. Use actual E14 Wilson specialization covariant_translation_stress_dec09.md (c0622959cf28b586e86b71bf18abdea4ca146998) (4),(19),(21),(23),(29),(30), original stage30 Wilson current_and_ward.md (05529a8a27a14f7d99d927dc5f1daac5a51e85f5) (1),(4),(6),(7), and ward_vertex128.md §5 exact two-leaf bond curvatures. The gauge variables here are periodic, even when all spin sections are AP. R127 positive bare site-vector norm remains the actual target. No continuum or field smallness assumed.

**New result.** The exact original local gauge contribution to the site breaking V_nu (E14 Wilson (21)/g²) is a sum of (i) full explicit backward differences of finite bilinear curvature currents (including its original gauge stress), (ii) a genuine cubic plaquette-chord local mark from exact multiplicative cube and plaquette commutators, and (iii) a product of two genuine covariant first differences of bond curvatures. The last product retains the genuine nonzero quadratic coefficient of ward_vertex128. The cubic term has actual normalized fixed-local pair moment O(beta^-1) under the undivided original strict-subpole source bound, not just a smooth chart estimate. The gradient product, divergence terms and fermionic parts still require physical low-spectrum estimates.

## 1. Actual gauge force in two-leaf bond geometry

Let f_{ij}(x)=(P_{ij}(x)-P_{ij}(x)^-1)/2 with P_{ij} the original forward loop (+i,+j,-i,-j). This satisfies f_{ji}=-f_{ij}, f_{ii}=0 exactly; coefficients refer to T_a with inner product <X,Y>=-2Tr(XY). Write all shifts below as **periodic adjoint gauge** shifts T_i (no AP on curvature), D_i=T_i-I, P_i^c=(I+T_i^*)/2, nabla_i=(T_i-T_i^*)/2. For the positive rho bond, the two-leaf variables from ward_vertex128 are
```
 A_{nu,rho}=P_nu^c f_{nu,rho},  B_{nu,rho}=(I-T_nu^*) f_{nu,rho}/2.
 F_{nu,rho}=(A_{nu,rho}+T_rho^* A_{nu,rho})/2,
 barF_{nu,rho}=A_{nu,rho}+(T_rho+T_rho^*-2)A_{nu,rho}/4.
```
These are exact noncommuting forward/backward base transports. The two incident plaquettes for directions kappa,rho can both be based with the inverse rho bond last, oriented (+kappa,+rho,-kappa,-rho) and (-kappa,+rho,+kappa,-rho); the second corresponds to -T_kappa^* f_{kappa,rho}. Taking the original derivative X_{(x,rho),a}S_W=-2∑Tr(XP) gives 2Tr(P T_a) for each of these loops (inversion invariance of the trace permits these orientation choices). Since 2Tr(P T_a)=-f(P)^a and the second f has opposite orientation, the coefficient force is exactly
```
 X_(x,rho) S_W = -2 sum_kappa B_{kappa,rho}(x).
```
Using original site-force definition (7) of current_and_ward, E_rho=sum_kappa (B_{kappa,rho}+T_rho^*B_{kappa,rho}). This is not replacing E by central clover divergence.

Let G_nu(x)=-sum_rho <F_{nu,rho}(x),E_rho(x)> be the raw original gauge-action site force pairing of E14. Denote scalar backward difference by Delta_i^-h(x)=h(x)-h(x-i), ordinary on gauge-invariant scalar contractions. Pointwise base transport gives
```
 G_nu = L_nu + sum_(rho,kappa) Delta_rho^- <T_rho F_{nu,rho}, B_{kappa,rho}>,
 L_nu = -2 sum_(rho,kappa) <A_{nu,rho},B_{kappa,rho}>
        -(1/2) sum_(rho,kappa) <(T_rho+T_rho^*-2)A_{nu,rho}, B_{kappa,rho}>.   (1)
```
This follows just by writing <F,T_rho^*B>(x)=<T_rho F,B>(x-rho) and inserting barF. It retains the literal site placement before any sum or smeared external test.

## 2. Exact cubic cube defect by six path permutations

For distinct i,j,k consider the six genuine length-three monotone paths from x to x+i+j+k, with orders ijk, jik, jki, kji, kij, ikj. Denote their SU(2) products L_{ijk}, etc. The successive relative products from this cyclic list telescope, in the written order, to I exactly:
```
 Q1=P_ij(x), Q2=Ad(U_j(x)) P_ik(x+j),
 Q3=P_jk(x), Q4=Ad(U_k(x)) P_ij(x+k)^-1,
 Q5=P_ik(x)^-1, Q6=Ad(U_i(x)) P_jk(x+i)^-1;
 Q1 Q2 Q3 Q4 Q5 Q6=I.
```
Here Ad(U) on a group element means conjugation, not its infinitesimal action. These identities follow by canceling the common last or first hop for each adjacent transposition of permutation order. Write E_l=Q_l-I. Expand the product in the exact ordered subset expansion:
```
 sum_l E_l = - sum_{I⊂{1,...,6}, |I|>=2} prod_{l∈I in order} E_l .
```
Apply the anti-Hermitian part map (M-M^*)/2 to both sides; norm contraction and Q_l^*=Q_l^-1 give f(Q_l) on the left. But the sum of these six f's is precisely minus the oriented covariant difference
```
 Bcal_{k,i,j}=D_k f_ij + D_i f_jk + D_j f_ki = -sum_l f(Q_l).
```
Consequently, on **every** original field,
```
 ||Bcal_{k,i,j}(x)|| <= C sum_{l<m} ||1-Q_l|| ||1-Q_m||.        (2)
```
All higher subset products cost a numerical constant because all chords <=2; each Q_l is a conjugate/inverse of an actual plaquette of this cube. Repeated direction indices give Bcal=0 by antisymmetry. This is a true local noncommuting multiplicative cube identity; it does not impose a vanishing *linearized* Bianchi identity on actual compact fields. In particular
```
 D_kappa f_{nu,rho}
  = D_nu f_{kappa,rho}+D_rho f_{nu,kappa}+Bcal_{kappa,nu,rho}.
```

Define a fixed local gauge-invariant cubic residue
```
 C_nu = sum_(kappa,rho) < f_{kappa,rho},
     P_nu^c Bcal_{kappa,nu,rho}
     + (1/2)[T_kappa,T_nu^*] f_{nu,rho}
     + (1/2)[T_nu^*,T_rho] f_{nu,kappa} >.                     (3)
```
Each commutator of the two actual shifts is (Ad(plaquette)-I) times the relevant ordered double shift, by the same exact path identity as ward_vertex128 §5, with the appropriate negative direction (if directions repeat the commutator vanishes). Thus each term of (3) is bounded by a fixed finite sum of products of THREE actual fundamental plaquette chords, after transporting the factors to the same vertex. The Bcal term is bounded by (2) and the fixed two translations of P_nu^c. No lower bound on a correlation or probability, no smooth-field uniformity assumption.

## 3. Exact local decomposition, before external-frequency selection

Set S_nu=sum_(kappa,rho) <f_{kappa,rho},D_kappa A_{nu,rho}>. Since A=P_nu^c f and D_kappa P_nu^c=P_nu^c D_kappa+(1/2)[T_kappa,T_nu^*], use the Bcal equation:
```
 D_kappa A_{nu,rho}
  = nabla_nu f_{kappa,rho}+ D_rho A_{nu,kappa}
     + P_nu^c Bcal_{kappa,nu,rho}
     + (1/2)[T_kappa,T_nu^*] f_{nu,rho}
     + (1/2)[T_nu^*,T_rho] f_{nu,kappa}.
```
Here P_nu^c D_nu=(T_nu−T_nu^*)/2 exactly. The second term paired with f_{kappa,rho} and summed is -S_nu POINTWISE by interchanging kappa and rho and using f_{rho,kappa}=-f_{kappa,rho}. Also <f,nabla_nu f>=(1/2)Delta_nu^- <f,T_nu f>. Thus
```
 S_nu = (1/4) Delta_nu^- sum_(kappa,rho)<f_{kappa,rho},T_nu f_{kappa,rho}>
         + C_nu/2.                                          (4)
```
For the two terms of L in (1) use actual discrete product identities:
```
 -2 <A_{nu,rho}, B_{kappa,rho}>
     = <f_{kappa,rho},D_kappa A_{nu,rho}>
         - Delta_kappa^- <T_kappa A_{nu,rho},f_{kappa,rho}>,
 -(1/2) <(T_rho+T_rho^*-2)A_{nu,rho},B_{kappa,rho}>
     = (1/2)<D_rho A_{nu,rho},D_rho B_{kappa,rho}>
        -(1/2) Delta_rho^- <T_rho B_{kappa,rho},D_rho A_{nu,rho}>.
```
First from backward transport of <A,T_kappa^* f>, second from T_rho+T_rho^*-2=D_rho−T_rho^*D_rho and the same base identity. Combining (1),(4) proves the original local force price
```
 G_nu(x)= sum_mu Delta_mu^- J_{mu,nu}(x)
            + (1/2) C_nu(x)
            + (1/2) sum_(kappa,rho)
                         <D_rho A_{nu,rho}(x),D_rho B_{kappa,rho}(x)>,
```
where the **explicit** fixed gauge-invariant bilinear current is
```
 J_{mu,nu} =
   sum_kappa <T_mu F_{nu,mu},B_{kappa,mu}>
   - sum_rho <T_mu A_{nu,rho}, f_{mu,rho}>
   + (delta_(mu,nu)/4) sum_(kappa,rho)<f_{kappa,rho},T_nu f_{kappa,rho}>
   - (1/2) sum_kappa <T_mu B_{kappa,mu},D_mu A_{nu,mu}>.        (5)
```
Every term is a true scalar contraction at its given lower anchor, with full possible coincident values. In E14 (21) its gauge contribution is V^g_nu = ∑_mu partial_mu^c T^{g,site}_{mu,nu}+g^-2 G_nu. Since the original gauge bond stress is T^g=(I+tau_mu)T^{g,site}/2, the site breaking therefore satisfies the exact all-field original identity
```
 V^g_nu = ∑_mu Delta_mu^- [T^g_{mu,nu}+g^-2 J_{mu,nu}]
          + (1/(2g²)) [ C_nu + ∑_(kappa,rho)<D_rho A_{nu,rho},D_rho B_{kappa,rho}> ].  (6)
```
No Haar (8) has been thrown away: it is part of the original stress in R127 and not part of the gauge site breaking defined by (21). Fermionic mark (29)–(30) separately has exact (6) of ward_vertex128.md. No altered definition of E14 is made. On a constant smearing the divergence in (6) vanishes periodically; the genuine nonzero quadratic example of ward_vertex128 must reside in its gradient product since C is at least cubic in actual chords. For arbitrary source profiles, the explicit differences in (6) must be kept with their exact shifts, not assumed physically small without estimates of their currents.

## 4. Actual normalized fixed-local coefficient price of the cubic residue

Use R107 lift_mgf_candidate.md e7c6b042fa24ed4d3bd7d59c7adb75302418b9c4 (1) with the independent review of the original H_sigma envelope, strict subpole, real all-AP original signed denominator: ∫ e^{eta beta I_p} dH_sigma<=C uniformly, I_p=||1-P||²/2. Thus by fixed-moment inequalities ∫||1-P||^r dH_sigma<=C_r beta^-r/2, r fixed, without a volume factor. From (2),(3), each C_nu local mark is bounded by a finite sum of triple chord products (not a uniform sup decay). Hölder under the same positive H_sigma gives
```
 ∫ |C_nu(x)| dH_sigma <= C beta^(-3/2),
 ∫ |C_nu(x) C_nu(y)| dH_sigma <= C beta^(-3),
```
uniform in any two anchors and including repeated plaquettes. No independence used. The exact physical g^-2=beta/4 means the true normalized pure-gauge cubic contribution to (6) has single absolute reading O(beta^-1/2), connected two-mark absolute reading O(beta^-1), at any distance (contact included). J, original T^g and the gradient product are bilinear, with analogous O(1) normalized two-mark local bounds after their beta factor, no extra derivative price on arbitrary rough fields. These conclusions are under the actual source-restored law, even though H_sigma is merely a positive envelope. They are not probabilities under a replaced physical transfer.

If a true reflection-padded spectral reading of an individual decomposed class is needed, project each *complete* term by the fixed geometric reflection appropriate to the original gauge site vector. The original total is such a real vector (F and transported force transform covariantly; original derivatives are geometric). Linear parity projection of all groups including J divergence preserves (6), local read extent and the chord-moment prices. For the resulting pure-gauge cubic real source on a fixed actual tau slab, true disjoint reflected square is positive in the original all-AP transfer. Its magnitude for one local translational anchor pair at a fixed separated lag is O(beta^-1) by the bound above. Removing a bounded h<=H0 exponential factor on the positive forward weight yields an actual local bounded-energy intrinsic square weight O(beta^-1), with all three spatial modes averaged by Parseval, **not a fixed physical low-momentum profile estimate**. This uses R111 genuine transfer and no compact-marginal RP assumption. Even this small local factor does not pay the R127 physical middle-band target after spatial and thermal normalizations; the gradient product and derivative terms may dominate. No full Ward or D06 closure.

Finite validation uses exact rational noncommuting SU(2) link/plaquette fixtures, independently enumerated six-cube relative products, actual gauge force via directed-link action derivatives, full local decomposition at each site and cubic residual bound. Lean certifies the finite pointwise telescoping/ordered product components; it does not formalize the analytic original measure. Distinct AI review required; no route/G/score alteration.
