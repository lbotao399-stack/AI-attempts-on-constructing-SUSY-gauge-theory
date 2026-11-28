# W5: exact overlap-channel subtraction for a Gauss-invariant external average

Actual kernel source is [normalized conditional gauge derivatives eq. (3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md), blob b87daed94a7e569aea587fe8b4033055e2efeb62: original normalized nonnegative tag likelihoods, then independent compact heatbath on each edge centered at its literal predicted link. Write r1 and r2 for the normalized central noise eigenvalues on the fundamental and spin-1 representations, respectively. For q>=0 they lie in [0,1]; character positivity follows by expanding exp(q tr/2) into tensor-power characters with nonnegative multiplicities, and the upper bound follows from normalization and |chi|<=dimension.

Let two oriented Wilson circuits consist of one common oriented path S (m>=1 distinct links) and their mutually edge-disjoint return arcs A,B (lengths p,r>=1, disjoint from S). Define z=tr/2, X=z(V_S V_A), Y=z(V_S V_B). Condition on original U and tag t; Q denotes literal centered predicted paths. Each private edge contributes its fundamental multiplier. Each shared edge must be integrated jointly in fundamental tensor square, with projectors P0 and P2 of ranks 1 and 3 and multipliers 1,r2. The group action on predicted links commutes with the projectors. The singlet contraction Tr(P0 (A tensor B))/4 is z(AB^-1)/4, and the triplet trace after division by 4 has magnitude at most 3/4. With s_Q=z(Q_A Q_B^-1)/4,

E[XY|U,t] = r1^(p+r) [s_Q + r2^m (X_Q Y_Q - s_Q)].

This exposes a genuine unsuppressed singlet overlap; treating loops as independent would lose it. The correction s(V)=z(V_A V_B^-1)/4 is itself a gauge-invariant closed-loop observable and undergoes exactly the same private-edge factor, with no shared factor. Thus psi=1+theta[XY-s(V)], |theta|<=4/3, is nonnegative; the external Haar mean is 1 by at least one private edge. Its actual W5 adjoint average obeys

||K*psi-1||_infty <= epsilon=(3/4)|theta| r1^(p+r) r2^m.

After original tag averaging this is unchanged by convexity. For a signed original mass P with positive and negative parts of total weight Z+ and Z-, the exact raw weighted partition satisfies Z_psi >= (1-epsilon)Z+ - (1+epsilon)Z-. Perform this averaging before normalization. The corresponding marked transport is Q_xi(K*psi)L and is generally not zero. This is an averaged, Gauss-invariant receiver; it neither controls a fixed outside V nor supplies the actual signed G2 floor.

Exact replay checks the singlet contraction with a finite design reproducing SU(2) fundamental first/second Haar moments, the rank-3 remainder inequality, and the overlapped shared-channel attenuation for a Haar/identity mixture in exact rational arithmetic. That design is a verification control, not a substitute for the actual heatbath proof.
