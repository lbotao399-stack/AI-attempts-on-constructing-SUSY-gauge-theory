# Same-law signed-to-absolute transfer for all literal #53 linear Ward marks

Original N6 periodic gauge, AP fermions, normalized product Haar, Wilson weight e^(−8 S_W), original orientation Pf (denote P), dimensionless |m|≤η=1/41472. Positive mass-piece certificate inherited from root beta8-mass package; checker SHA c421a52d418c566b1d9b2d9daf2856a63e438834c77108bc312d9c0969e3f331 and receipt SHA e4e2611a5c8b2e11a29a7528e0e684f1007c63637d442c03ce547509af7cd521 certify Z_+>10^−9224 independently of this transfer. The refined bad event here uses the same proven N6 scalar Fourier Green bound. Original #53 source pin 9862aa2a5fe6493ebf35960501100dab6570dc5f, ward_sample.py blob 6ba66af49d6d1b7c92b030c2ca137bc2cb092a71.

## Literal mark bound and global direct cofactor (no inverse at zeros)
The unit quaternion native four-leaf clover has each plane's vector norm ≤2 (sum four vector parts divided by 2). Clifford matrices of the respective planes have Frobenius 2 and are orthogonal in Hilbert–Schmidt, with gamma0 factors unitary. For T current replacing the 6 clover bivectors by the 3 electric gammas gives no larger row. Thus a single source row of E,B,or full χ spin and color has norm ≤4 sqrt6, and the first-site row formed by summing all actual 216 spatial positions has Frobenius ≤4 sqrt(6*216)=144. Both native projectors C,Cγ0 are unit spin matrices (after native right-hand Wick/source conversion, trace I,γ0); Cauchy–Schwarz of the actual bilinear gives |O|≤144·4 sqrt6||D^-1||<1412||D^-1||. Central half forward/minus-backward weights have absolute sum1, and the 4 origins are averaged, not independent factors or extra multiplication; no hidden normalization by spatial volume. All 18 raw native channels covered.

Set n=12*6^4=15552 and p=n/2=7776. Original Wilson D=(4+m)I+H has exact ||D||_F²=n[(4+m)^2+4]: N6 diagonal and eight directed site links are distinct, each link adjoint orthogonal; each spin projector has rank2, so 8 per-site Frobenius squares of rank2⊗color3 give 4n. AP only changes signs. C is fixed unitary; M=CD skew unitary Takagi is paired singular values s_j. For invertible D, ||P D^-1|| equals max product of pairs excluding one, ∏_{j≠k}s_j; the same norm bound survives by polynomial cofactor continuation. AM-GM gives ≤ [(p/(p−1))((4+η)^2+4)]^((p−1)/2). Exact squared power test proves |P O|<10^5062 globally, including roots through direct cofactor. Same Frobenius proof for unmarked P gives |P|<10^5059. No speculative sign or numerical small-pivot inverse is used.

## Exact bad event and corrected normalization
Let W be original covariant Wilson Laplacian (Re D=W+mI). Set ρ=10^−7. If λ_min(W)>η+ρ, then original ||D^-1||≤1/ρ and P>0 by positive real mass ray. P<0 lies already in bad threshold η. From a unit real spin/color component with covariant Rayleigh ≤k, original N6 scalar amplitude Poincare and Green inequality certify each site's amplitude ≥a; choose sqrt-down b from (1−2k)/1296 and sqrt-up sqrt(k*Green), a=b−sqrtup. For each site sphere Euclidean chord-net δ, product Haar squared chord errors for a fixed net assignment are iid Uniform[0,4]. The total squared budget is Q=(sqrt(2k)/a+144δ)^2. Union over floor(16/δ²)^1296 assignments and simplex bound Q^5184/(4^5184 5184!) yield p_bad upper. AP negation does not change one-link Haar spherical distribution; it is retained in original transports. Exact integer powers give p_bad<10^−14777 at η and <10^−14770 at η+ρ. Since e^(−8 S_W)≤1, negative vacuum/Z_+<10^−494, negative mark/Z_+<10^−491, and enlarged bad mark/Z_+<10^−484.

Let A=∫_{P>0}|P|O dμ, B_-=∫_{P<0}|P|O dμ, Z_± same without O, with dμ=e^(−8S_W)dHaar. Zero-P sets use the cofactor continuation and do not cause a divergence. With O_a=(A+B_-)/(Z_++Z_-) and O_s=(A−B_-)/(Z_+−Z_-), exact
   O_s−O_a = 2 (Z_- O_a−B_-)/(Z_+−Z_-).
Do not drop the second normalization term Z_- O_a. Independently split O_a into good plus enlarged bad, obtaining |O_a|≤1412/ρ+10^−484<1.413e10. Inserting both sides gives uniform |O_s−O_a|<2.825·10^−484 per literal channel. All exponent displays are checked by rational powers and exact thresholds, not floating logarithms.

## D/B implications and strict limitation
For each source deck c,τ,s as original paired projections, D=c1 τ2−c2 τ1, B=s2 τ1−s1 τ2. For absolute marks ≤A_*=1.413e10 and all channel differences ≤δ_*=2.825e−484, each quadratic determinant differs by ≤4 A_* δ_*+2 δ_*² <2e−473. This does not prove either value nonzero or calibrate signed Ward mass. A *separately verified* |D_a|>ε_D yields conditional ratio error ≤(ε_B+|B_a/D_a|ε_D)/(|D_a|−ε_D); if that denominator margin is absent, remain UNKNOWN. Absolute sign control at this fixed bare box is not a tuned trajectory, nonlinear root, variance audit or continuum limit. No new factors/solves, sampling or Git.

Replay the miniature exact integer check: python -B -W error check.py


The original positive partition anchor is sibling `../b08_signed_native_vacuum/`
at 63343f30a8a38809d184b6cb4a88f702bbcd2a8f. For any given real mass in the
proved cap, the free AP operator is nonsingular, hence P_m is not the zero
analytic function of the link coordinates. Its zero set is Haar-null
on this connected compact analytic product manifold. The unsigned mark
sign convention exactly at zero therefore has no effect on integration;
the raw cofactor continuation is independently bounded even at those zeros.
Independent source-line review and exact arithmetic replay checked both
the partition and the marked-transfer certificates.
