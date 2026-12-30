# Fixed-strip linear contraction for the literal flat Wilson–Majorana block

**Scope.** A supplier for #149/#151, not a milestone claim. It takes the literal collapsed ratio-three contact of #157, not coordinate decimation or a direct ratio-L contact. At flat links (including compatible constant toron lifts) it strengthens the bilinear component of #177, Theorem 4.1(2): no separately assumed output-strip bound and no radius loss relative to the input weighted operator norm. Generated Grassmann terms, curved gauge integration and physical Ward calibration are not supplied.

**Pins.** #157 at dcca26f87e9dd50114da3be53f0aa06591ec14cc, n1/research/cliff40_20261126/01/composed_kernel_and_gap.md, (4)–(6), (10)–(13); #177 archived at archive/pr-177, n1/research/cliff40_20261126/05/covariant_dirac_reference.md, (4), (6), (7), (10), (13), (22)–(25), (35a); PR #279 (unmerged at inspection), H_step. Massive QCD donor 53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7, proof/YM/Massive/Target/Tower.lean, Scheme.spacing, Run.Carried, Run.Actual; proof/YM/VStages/MirrorW.lean, Tavern, Affair.mirror. Those donor declarations transport one actual density, not fresh free references at each step.

## Statement

Take L=3^j, j>=1, real z in [1/2,2], real mu with |L mu|<=2^-16 and 0<alpha<=2^-25. Let D=D_{mu,z}+R be a periodic flat matrix symbol, with R(0)=0, all first derivatives zero and A=alpha^-2 sum_r exp(alpha|r|_1)||K_R(r)||<=1/1024. Use charge-compatible R if realizing the symbol as Majorana. Let D_L be the bilinear from the literal L collapse. For |Im p|_infinity<=2 alpha it is holomorphic and

    ||D_L(p) - D_{L mu,z}(p)|| <= 2800 A/L .
    sum_r exp(alpha |r|_1)||K_{D_L-D_{L mu,z}}(r)||
       <= 2800 alpha^-2 S(alpha) ||K_R||_alpha/L,

where S(a)=((1+exp(-a))/(1-exp(-a)))^4. Thus choosing L>5600 alpha^-2 S(alpha) gives a half-contraction at the unchanged exponent. On compatible flat thermal torons the lifted weighted row/column bound follows by periodization with the original signs/transports, with no volume factor. This does not give a small ratio-three contraction constant, nor remove the signed mass cap |L mu|.

## Proof

Write q_l=(p+2 pi l)/L, taking real representatives when bounding norms. For the centered cell B of L^4 sites let phi_l=L^-4 sum_{x in B} exp(i q_l.x), w_l=phi_l^2, and c_L=(1-L^-1)/2. Exact finite alias orthogonality gives sum w_l=1 and sum |w_l|=L^-4 sum_{x in B} exp(-2 Im(p).x/L)<=exp(4|Im p|_infinity)<=17/16. The exact collapsed covariance off the pole loci is

    G_L = c_L I + L^-1 sum_l w_l D(q_l)^-1.

For R=0 this equals D_{L mu,z}^-1: multiply each continuum weight of #177 (4) at q_l by w_l and use the sine quotient. The phase signs square to one, and the pairs (l,n) exhaust the continuum indices of p+2 pi(l+L n). The factor L from rescaling the continuum Dirac inverse cancels L^-1; the scalar contact plus 1/(2L) is 1/2.

**Inverse comparison away from the principal small-real-momentum region.** For q=u+i eta with |u|_2>=1/(64 L), every continuum image u+2 pi n is at least |u|_2. Both |mu|/|u|_2 and |eta|_2/|u|_2 are <=1/256. The Clifford inverse bound in #177 (9) is then <=17/(16 |u|_2), and with its complex continuum Parseval bound the reference covariance norm is <=1/2+2(17/16)^2/|u|_2 <6/|u|_2, since |u|_2<=2 pi. Taylor's integral remainder and max_{t>=0} (t^2/2)exp(-t/3)=18/e^2<3 give ||R(q)||<=3 A max_nu|q_nu|^2<=4 A |u|_2^2, because |Im q|_infinity<=2alpha/3. Thus ||D_ref(q)^-1 R(q)||<=24 A |u|_2<1/4. The exact resolvent identity yields ||D(q)^-1-D_ref(q)^-1||<=192 A. All aliases are in this region for |Re p|_infinity>=1/64. Therefore ||G_L-G_ref,L||<=204 A/L. By #177 (7), ||D_{L mu,z}||<=3, so ||D_{L mu,z}(G_L-G_ref,L)||<=612 A/L<1/3. The perturbed output norm is <=9/2 and its difference is <=2754 A/L.

**Pole removal.** For |Re p|_infinity<=1/32 all nonprincipal aliases have |u|_2>=6/L, and hence obey the previous comparison. Put
    P=L D(p/L), B=c_L I+L^-1 sum_{l!=0} w_l D(q_l)^-1.
The centered filter has |w_0-1|<1/7: |p.x/L|<=1/16+2sigma, sigma=2alpha<=2^-24, so |phi_0-1|<=exp(1/16+2sigma)-1 and |phi_0^2-1|<=exp(1/8+4sigma)-1<1/7 (use exp(t)<=1/(1-t) for the discarded 4sigma and the first two nonconstant terms separately, or exp(t)<=1+t+t^2/[2(1-t)] for t<1). Thus ||B_ref||<=1/2+17/16-6/7<3/4 and ||B-B_ref||<=204 A/L, so ||B||<1. By the pole-free formula #177 (10), ||P_ref||<=3(2^-16+1/16+2^-23)<1/5; ||P-P_ref||<=3 A/(256 L), giving ||P||<1/4. Consequently U=w_0 I+P B and U_ref are within 1/7+1/4 of identity. The perturbed output equals U^-1 P, holomorphic even when D(p/L) is singular. The original collapsed fluctuation determinant equals det(U) times the nonprincipal diagonal determinant divided by (L c_L)^4, by the determinant lemma and analytic continuation; thus the same expression is the genuine Schur output there. The difference is bounded by 2||P-P_ref|| + 2||U-U_ref|| ||U_ref^-1 P_ref|| with ||U-U_ref||<=||P-P_ref||+||P_ref||||B-B_ref|| and ||U_ref^-1 P_ref||<1/2. This is < 52 A/L. The two regions overlap and define one periodic holomorphic symbol. Shifting the Fourier contour to imaginary height 2 alpha gives the claimed norm at alpha. Compatible flat toron path factors depend only on endpoints on the cover; their thermal projection preserves the bound by triangle inequality.

## Missing all-depth supplier

#177 (35a)'s curved iteration is not a substitute. If 0<gamma_in<=1, M_s>=3 implies alpha_{s+1}<=3 alpha_s/26; for s>=1, M_s>=12 S(alpha_s/3)/gamma_in>=972/(gamma_in alpha_s^4), hence alpha_{s+1}<=gamma_in^2 alpha_s^5/2592. Thus the displayed bound's S(alpha_j/4) prefactor grows faster than its 3^-j/2 shrinks. This is a limitation of that bound, not evidence of actual loss of locality. For C17 the new flat fixed-strip estimate still needs a curved, integrated next-input estimate at the original thermal kernel and one tuned mass/source trajectory; the donor's Run.Actual is not obtained from this bilinear comparison. Lean was not run.