# Original K0 pairing pressure: exact budget obstruction and correct paired recentering

Original N6 AP beta8 spatial, zero bare mass, canonical Wilson F. Builds on native matched relative homotopy packet cee2a1b69e. Holds gauge-constant kinetic endpoint K0 and original spatial v_W throughout this finite proof. No endpoint thermal estimate substituted.

## Exact unavoidable pairing pressure in the old normalization

Let S0=∫v_W det B and S1=∫v_W F00 with F00 original paired vacuum weight. M=B^-1/4, P=(i/2)εσ·(T−T†). Set L=ε^-1P Hermitian; M commutes with ε because spin scalar. Native coherent Gaussian vacuum formula gives
  F00/det B = sqrt det(I+M^1/2 P† M P M^1/2).
The compressed K0 AP total trace at full pairing is at least S1^6 by Jensen on the actual constant gauge/Fock vacuum. The previously proved no-pair anchor gives Z_total(K0,P0)<1.27·S0^6.

Let Hs=Σ(T+T†), M=(1/4)(I−Hs/8)^-1. On genuine N6 spatial bipartite lattice, staggered site parity sends Hs→−Hs and P→−P. In Hs eigenbasis pair (x,y)=(h_i/8,h_j/8) simultaneously with (−x,−y) using equal |P_ij|² weight. Average of the two reciprocal factors is (1+xy)/[(1−x²)(1−y²)]≥1 for |x|,|y|≤3/4: x²+y²+xy≥(x²+y²)/2 and x²y²≤(9/32)(x²+y²). Therefore ||M^1/2 P M^1/2||_F²=Tr(M P† M P)≥||P||_F²/16=1944/16=121.5 pointwise.

For D=6−Hs, P†P≤3D from elementary covariant shift Cauchy; M^-1=I+D/2. For arbitrary v, |v†Lv|/v†M^-1 v≤sqrt(3d)/(1+d/2)≤sqrt(3/2) with d=v†Dv/||v||². Thus M^1/2 L M^1/2 Hermitian norm ≤sqrt(3/2), same singular norm for M^1/2 P M^1/2. Concavity secant log(1+x)≥[log(5/2)/(3/2)]x for x∈[0,3/2] applies to the actual squeeze singular squares. Combining gives
   F00/det B ≥ (5/2)^(81/2) ,
   Δ_pair = log[ Z_total(K0,P1) / Z_total(K0,P0) ]
          >243 log(5/2)−log(1.27) ≈222.4196 nats.
This alone exceeds the old conservative allowance 162.3315 nats even before temporal angular activation. The earlier base bound might be very loose and this is NOT a lower for actual final Z/m0^6, nor proof against G1. It specifically rules out paying the old allowance as stated. The expansive vacuum renormalization ought to cancel in the matched ratio.

## Exact paired normalization and meaningful remaining budget

Use the actual common paired amplitude S1 both in F11 and in K0 thermal trace. For a single varying spatial link use native H=[[4B,P†],[P,−4B]], exact F00²=a^(2q)det H. Let E be its 24 endpoint Nambu indices. The normalized H using both factors diag((4B)^−1/2) is [[I,L̃†],[L̃,−I]], inverse norm≤1 (its square is diagonal ≥I). Therefore ||(H^-1)_{EE}||≤||M restricted to the two spatial endpoints||. Positive coefficient covariant path expansion compares each block by free spatial return amplitudes, diagonal m_free=30479/108108 and nearest m_near=(4/3)(m_free−1/4) from exact free resolvent equation. Their sum is 15035/46332<1/3. Single-link ΔH rank≤24 and norm≤2 (Δ(4B) and ΔP each norm≤1), so determinant lemma gives F00'/F00≤(5/3)^12 uniformly; reverse by swapping configurations. Thus the true conditional density in v_W F00 /S1 is at least (3/5)^12 times the normalized scalar four-staple Wilson one-link conditional.

Sharper uniform actual scalar conditional covariance: align real u, β8 staple t≤32, Haar radial ∝sqrt(1−u²). For t≤2, compare normalized density ≥e^-4 and minimize over affine offsets. For t≥2, write s=t+1, choose axial bands A=[1−3/s,1−2/s] and B=[1−1/s,1−1/(2s)]. The partition is <(2/π)sqrt2 e^t t^-3/2 by extending tail in y=1−u and Γ(3/2)<1. Direct integration lower gives P(A)≥e^-3(t/s)^(3/2)>1/64 and P(B)≥(e^-1/4)(t/s)^(3/2)>1/32. Distance ≥1/s≥1/33. Axial variance >1/(64·32·33²)>4e−7; each transverse variance from band B >1/(32·3·66)>4e−7. All rational comparison checks attached. Original affine effect of one external raw link in a single magnetic clover leaf and real-orthogonal original spin rows then gives E_(v_WF00/S1)||f||² ≥486·4e−7·(3/5)^12.

Since Y=A_s^-1≥7/85 from native spatial Wilson geometry and F11=F00 Y, actual magnetic m0/S1 ≥η(7/85)·4e−7·(3/5)^12>3.2e−11 and (S1/m0)^6<10^63. Thus sufficient final matched response is
    log[ Z_total(K0,P1)/S1^6 ] + Δ_heat <97 log10 + log3.16 ≈224.5013 nats
where log10 in the arithmetic expression denotes natural log of the number ten. First term is now genuine P_sing-compressed relative paired Fock pressure after removing common vacuum exponent; second is the exact β_t homotopy from prior packet. The first is ≥0 by vacuum Jensen, but has no useful upper here. This is a new meaningful quantitative allocation, not a claim that both terms fit it. Match same original F00 and no frozen-shape replacement. CPU only, no chain, GPU or publishing.

Replay python -B -W error check.py (integer/Fraction thresholds).
