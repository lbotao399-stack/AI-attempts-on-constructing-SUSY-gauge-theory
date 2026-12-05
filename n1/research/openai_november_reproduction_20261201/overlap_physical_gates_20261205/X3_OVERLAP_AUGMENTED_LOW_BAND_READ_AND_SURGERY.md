# Exact augmented top low-band audit and one-sided compact surgery suppression

Original native adjoint AP overlap D, physical D_m=m+(1−m)D, actual fixed-rank C14 P=Q*Q, t~N^-1. q_m=Pf(C[D_m+tP]), positive oriented; keep original Wilson/collar weight, common C14 constant and all ordered source normalization. Two complementary results: an exact necessary/sufficient empirical test in actual augmented units; and a true cold-image conditional suppression factor for the packed neutral obstruction. Neither is an ambient spectrum law.

## 1. Exact pressure observable under the actual augmented law

Set F=D+tP, B=I+tP, A=B^-1/2 F B^-1/2, G=A* A, α=t/(1+t), L=Q(I−D)B^-1/2. Expanding GW directly,
  Re F−F* B^-1 F=α (I−D)*P(I−D),
so Re A−G=α L*L≥0 and A is a contraction. With K_m=(1−m²)G+m² I, exact physical mass gives
  [(1−m)A+mI]*[(1−m)A+mI]=K_m+2m(1−m)α L*L .
For m>0, K_m is strictly positive; the determinant lemma with the genuine terminal rank and original positive Pf phase gives exactly, on q0>0,
  w_m := log(q_m/q_0)
      = (1/4) Σ_j log[(1−m²)+m²/s_j(A)²]
        +(1/4) log det_r[I+2m(1−m)α L K_m^-1 L*].
Interpret w=+∞ at q0=0 and exp(−w)=0. Every term is nonnegative, including the precise terminal overlap geometry. If Z_m=∫ q_m w_W and ν_m is its exact augmented top probability,
  Z_0/Z_m = E_{ν_m} exp(−w_m)
exactly. The denominator notation here is the same t-lifted massless normalization, not the zero-contact vacuum.

**Operational necessary information.** For any a>γ, if Z_m/Z_0≤N^γ then
  ν_m{w_m≤a log N}≥N^-γ−N^-a.
Conversely ν_m{w_m≤a log N}≥N^-u and a+u<1 suffice for Z_m/Z_0=o(N). This is a quantitative coarse-state target with the original probability units: it can be tested by reading the fully lifted AP low singular values and the compressed rank-r contact determinant on the *same* histories, then lower-bounding their joint augmented event mass. No substitute made from independent histories or massless Pf weights. Costs split into exactly the following geometric requirements on a polynomially occupied event. For m=κ/N² and fixed κ>0, at s≤m each summand is ≍1+log(m/s); in particular there can be only O(log N) such s, and only O(1) with s≤N^-2−ε for fixed ε>0. More explicitly those deepest modes consume at least (ε/2+o(1)) log N each in w, allowing at most (2a/ε)+o(1). For m<s≤1/2 the sum is comparable to m² Σ s^-2, i.e. weighted dyadic occupation Σ_j 2^-2j n_j with n_j=count(2^j m<s≤2^{j+1}m); it must be O(log N). Singular values above 1/2 contribute O(m²V)=O(1). The contact cost requires actual spectrum of the Gram L K_m^-1 L*, not just r; the crude norm ≤C/m² gives only O(r log(1+t/m)), which cannot plausibly be charged at no cost. Conversely bounds on these quantities with total coefficient <1−u give the stated micro ratio. The index-neutral packed neutral arrays of X3_OVERLAP_AUGMENTED_ENTROPY_AND_NEUTRAL_LOW_BAND.md have w≥c k log N and violate this spectral event; this exact relation alone does not estimate their probability.

## 2. Genuine cold-image one-sided surgery suppresses the packed low-band array, even at microscopic positive mass

Let admitted U be compared to an admitted repaired V by changing J fixed-size compact cores, in a common exterior. Both retain original AP and Wilson H gap. At m=κ/N² suppose the repaired original augmented reference obeys:
  (i) ||F_{V,m}^-1||≤CN;
  (ii) for every edited core endpoint injection E_i and actual donor R_U(s)=(H_U−is)^-1,
       ||F_{V,m}^-1 γ5 R_U(s) E_i*||≤C/(1+|s|).
A flat or globally O(1/N)-near-flat repaired field qualifies *for arbitrary admitted U*: factor F_{V,m}^-1 as a uniformly bounded left multiplier times D_free^-1 by Neumann, fixed-rank terminal Woodbury and the microscopic mass bound, and use the free inverse-square local Gram with gapped CT donor localization. A general repaired field need not qualify given only (i), or given only Wilson-H locality.

Let M=F_{V,m}^-1 F_{U,m}. The exact complete sign difference imaginary-axis integral, with donor U on the left and V on the right, yields ||M−I||_1≤C J+C_r. Each core update has fixed rank and bounded operator norm; use (ii) on the left, uniform gapped resolvent on the right, integrate (1+|s|)^-2. The true changing source P_U−P_V costs t||F_{V,m}^-1||·rank≤C_r only once. This is a one-sided calculation and never inverts the bad overlap or its top lifting. If k lifted directions of F_{U,m} have singular values ≤C/N², then k singular values of M are ≤C'/N by (i) and min-max. All other singular values downward satisfy s_j(M)≤1+s_j(M−I), so their product ≤exp(||M−I||_1). Master bound:
  q_m(U)/q_m(V) ≤ exp(C J+C_r) (C'/N)^(k/2).
For the true packed neutral array, the low subspace of F_{U,0} was N^-2−ε and survives as O(N^-2) on F_{U,m}, because its literal mass perturbation is m(I−D) of operator norm O(m). Thus k is proportional to its native finite core count J. The microscopic **augmented** top pressure penalty survives and does not assume massless volume comparison. Stronger local approximation could improve the N^-k/2 gain; operator (i) alone gives precisely the stated factor.

If a gauge-local repair injection preserves Haar up to factor B^J, decreases S_W by e per core, and lies within charts where the original collar weights have bounded ratio C^J (e.g. deep strictly interior fixed templates and cold images), integrate exact same-exterior raw densities to get probability ratio upper
  exp[(C+log B)J+C_r−β eJ] (C'/N)^(k/2)
relative to the *actual repaired image mass*. For the explicit cold template geometry, the shape tube map is a product of translations of finitely many real SU(2) chord links after patch tree gauge, undoing each template; this has unit Haar Jacobian. Take all local shape radii small enough to keep repaired image cold and the activated array in its raw low-spectrum event, and choose fixed strictly interior compact cores with positive action cost. The estimate is a true normalized conditional comparison with same local exterior and physical m, not a global frequency bound: rough repaired image families with (ii) have not been shown to cover typical neutral defects. In particular none of this compares their image mass to the full augmented law, and no independent-cell inference is made. No score claim.
