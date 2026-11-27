# C15 three genuine continuous fine-center gauges: exact star response

Original same fixed-output N6→2 AP m=0 first bare lift, z=log2,
and two native marked outgoing V=T=iσ1 links as
c15_w5_weighted_exterior_pair.md SHA
1c47a899bf23b09c04e28930360f67c60e9d509fec08113738d5273f7d7c40a3,
now with continuous SU(2) at c=a+e1, in addition to a,b=a+e0.
All V stay fixed; keep actual complete labels/Pf/normalizers.
Original October pin 3456e5e75cf8d4cd558955a5c7638fba2d68f464,
Block.lean b5b53828c5fb3fe94e1a69a4b0a24625371290ad 32–51,53–79,
History.lean 33365810cb4e12dac569e2e3b8d5436268614c0f 120–128.

With actual residual exterior fields P_a,P_b,P_c and oriented pair
matrices M_ab,M_ac, the true three-center orbit is
 F(λ,τ)=∫_S³ exp(P_a·h) Z(||W_b(h)||) Z(||W_c(h)||) dh,
 W_b=P_b+M_ab^T h, W_c=P_c+M_ac^T h,
 Z(r)=Σ_{n≥0}(r²/4)^n/[n!(n+1)!].
Indeed b,c are not adjacent; their two genuine Haar leaf integrals
strongly condition on the same root h. Actual λ varies M_ac, and τ
varies P_b. For U_j=Z'(||W_j||)/||W_j||, define
 L_c(h)=U_c W_c·(∂λ M_ac^T)h, L_b(h)=U_b W_b·∂τ P_b.
After stripping only the common exterior factor, the true raw jet is
the common root integral of (Z_b Z_c, Z_b L_c, L_b Z_c, L_b L_c).
The connected angle contact is (F F_λτ−F_λF_τ)/F² and includes
the actual normalization. Equivalently take covariance of L_c/Z_c
and L_b/Z_b under the genuine root density. The leaves factor only
at fixed h. An invariant χχ mark multiplies each raw jet before
any remaining exterior integration and is constant on these orbits.

**True flat native control, both distinct angles.** Use U=I,
coordinate e0=1,e1=T and J=left quaternion multiplication by T.
At a, four exterior labels remain unmarked and all have V=I.
At b there are five unmarked and one marked exterior labels.
At c all six exterior labels are unmarked.
Thus P_a/z=4e0, P_b/z=5e0+e1, P_c/z=6e0,
M_ab^T/z=2I, and M_ac^T/z=I−J: the reverse positive label
contributes I, and the marked outgoing contributes −J to the
leaf-c field. Actual left λ rotation multiplies V=T by
exp(λT), so dV/dλ=T²=−I and dM_ac^T/dλ=−zI.
The actual external τ derivative of P_b is −ze0.
For x=h0,y=h1 this gives
 ||W_b/z||²=30+20x+4y, ||W_c/z||²=38+12x+12y;
 L_b/z=−z U_b(5+2x), L_c/z=−z U_c(1+6x).
In particular the λ mark does not contribute as an exterior
linear derivative on a. There is no bare mixed contact in the
two distinct original marked edges.

The verifier exactly integrates Haar monomials on S³:
E x^(2i)y^(2j)=(2i)!(2j)!/[4^(i+j)i!j!(i+j+1)!]
and zero for an odd power. It uses degree-30 exp, degree-16
radial Z, and its derivative, positivity/geometric tails at
|P_a·h|<3 and ||W_j||²/4<9 (||W_j||<6). Each leaf raw jet
scaled by z per mark is bounded in magnitude by e^6<512
since the original leaf scores h·k and k0 have absolute value
at most 1. Root exp <32 and its polynomial <33 in magnitude.
The log2 rational radius <10^-15 costs at most
20·2^20·10^-15 per whole raw jet (combined exponent divided
by z has abs <20 throughout). Propagating explicit rational
errors <2.242e−8 per raw moment through the normalized
denominator yields:
  F_λ/(z F) ∈ (−0.505,−0.503),
  F_τ/(z F) ∈ (−0.666,−0.664),
  ∂λ∂τ log F / z² ∈ (0.0056796204,0.0056796214).
All intervals are strict, deterministic and verified independently
of any random sampling or estimated moment.

The strict signs also hold at the actual nonflat ε=10^-22
control of c15_w5_both_s3_nonflat_pair.md, with uniform original
predictor radius δ=600·43^4·21 ε. The three continuous coarse
rotations are actual fine gauge rotations; uniform branch error
is unchanged by all of them, including when λ now changes an
internal shared link. Over all 64 retained coarse noise labels
the in-orbit exponent perturbation is ≤64zδ,
TV≤32zδ; scores individually differ by ≤δ in scaled units.
As they are distinct edges, the normalized mixed angle error
is ≤196δ<10^-9 by direct moment normalization. Positivity
persists at this concrete curved control where the complete
χχ mark strictly differs from its flat value, but it is still
constant within the three-center orbit, so this signs log
contact, not the normalized χχ mixed response of the
ambient quotient. The previously discrete flip at c is now
absorbed by Haar invariance, and is no longer a distinct
three-center exterior. No samples/GPU/Git/Calendar.

