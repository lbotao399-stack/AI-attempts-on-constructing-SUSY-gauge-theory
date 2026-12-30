# A positive mass-susceptibility criterion for the opposite-Weyl low spectral band

27 December UTC. Research-only, not D01.2 completion. Exact same admitted, zero-center all-four-axis AP, single positive Majorana integral. Source conventions from chiral_two_point_spectral_variation.md blob 1bcbf1a3c107dd80a44f891f6471bb1472694882; common physical mass tangent scalar(3) overlap_charged_scalar_dec25.md blob 3c4ac85e8fb875b02a9c89d58229b48954abe62f; Ball §§1–4 overlap_charged_ball_dec25.md blob 9b86433e4e8de9295209f37ab5a6b33fd5ca98b6. Use the original half overlap D+D*=2D*D, D*=chir D chir, D_m=m+(1−m)D. Vacuum gauge weight p_m nonnegative m≥0 and exterior polynomial at m=0; chirality kernel dimensions even and index multiple four.

## A. Exact susceptibility gives positive inverse-square moment

Freeze raw gauge-dependent chiral test column v at m=0, including physical site factors, transport and retained coisometry. Pair it with its charge-transpose row so the same-Weyl source contraction equals the inner product <v,D_m^{-1}v> in the invertible sector; the overall positive-Berezin source sign is fixed as in same-Weyl(1). Let C_v(u) be the actual undivided two-row coefficient in this sign, divided by Z_{m}, m=b_N u. In this definition omit shared blocking noise (known separately), and use the frozen raw columns, not mass-dependent fitted field renormalization. At u=0 use the full exterior coefficient through singular strata. On an invertible field with spectral projectors E_lambda of |D|, its same-Weyl part is

 F_m(lambda)=[m+(1−m)lambda²]/[m²+(1−m²)lambda²].

Indeed D_m*D_m=m²+(1−m²)D*D, and the chiral-even part of D* is D*D. Thus F_0=1 and F'_0=lambda^{-2}−1=|D^{-1}−1|². The positive Majorana weight at each invertible field is an even polynomial in m (nonzero GW pairs and endpoint eigenspaces); at a singular field with k kernel coordinates it vanishes as m^{k/2}, with k≥4 even and in multiples of four at trivial center. Its first derivative vanishes. The possible two-row zero-mode coefficient at m>0 is p_m/m times ||E_0 v||² in the same sign. Its derivative at zero is nonnegative (nonzero only for k=4); all nonzero spectral terms have vanishing derivative there. Z'_0=0 as well. Since the original undivided source is polynomial and its normalization nonzero at zero, these derivatives can be integrated at fixed finite cutoff without any inverse at a singular field. Consequently

 C'_v(0) ≥ b_N E_0 ||(D^{-1}−1)v||²,

where E_0 expectation uses p_0/Z_0 and the moment is evaluated on the invertible set only, zero on the singular stratum. This is a lower bound on the source susceptibility, not a claim of uniformity. It is essential to keep the sign of the paired source and the original p_0. For centered subtraction of the identity or frozen noise, their mass derivative at zero is zero; any actual external mass-dependent row factors must instead be removed exactly or bounded separately.

## B. Arbitrary sharp partitions controlled by the positive moment

Let K=D^{-1}−1, a chirality-odd anti-Hermitian operator on the invertible sector. On the set 0<lambda≤t<1 its singular value is s(lambda)=sqrt(lambda^{-2}−1), so s^{-1}≤t/sqrt(1−t²). For any disjoint measurable partition B_j of this fine window, polar decomposition and orthogonal Cauchy−Schwarz yield, pointwise,

 Σ_j |<v,E_{B_j} K w>| ≤ t/sqrt(1−t²) ||K v|| ||K w||.

Proof: write K=U S with S=|K| commuting with E_B, and insert S on both test vectors, so the remaining restricted middle operator U S^{-1} has norm at most t/sqrt(1−t²). Sum by orthogonality. All opposite-Weyl contributions of the identity term vanish separately; at mass zero all singular-field two-row coefficients vanish because k≥4. With bounded observed gauge spectator L, take absolute values before the gauge integral, then apply Cauchy−Schwarz there and part A. This gives

 Var_{[0,t]} ≤ ||L||_∞ [t/(b_N sqrt(1−t²))] sqrt(C'_v(0) C'_w(0)).

This is an exact positive sufficient criterion for the previously unresolved opposite-Weyl low window. Both test columns already contain physical units; there is no missing extra a or block-width factor. No spectral resolution of the reconstructed Hilbert-space Hamiltonian was substituted for the fine overlap |D|.

## C. What current normalized mass disk can and cannot immediately supply

Ball §4 provides at each fixed finite physical period a uniform-in-cutoff normalized disk in u for the compensated mass and compact mixed *subtracted* functional. The explicit mass-only extensive scalar cancels, but mixed local jets must be restored for the original observables (Ball §3). Accordingly, for any fixed retained row pair for which its raw same-Weyl coefficient C_v is covered by the uniform bound on this disk (or can be exactly reconstructed from the bounded terminal auxiliary readings at fixed retained resolution with controlled original external dilations), Cauchy's derivative bound supplies a cutoff-independent C'_v(0). The latter boundedness must be checked per source list; Ball does not assert it for arbitrary independently N-born raw coincident derivatives. In particular one should not use just the bounded analytic f_N(u)=mu_0(b_Nu)/a_0, which is a different effective mass reading.

Under that precise uniform derivative hypothesis at each fixed period the displayed estimate gives O(epsilon) for the physical *mass-tangent* window t=b_N epsilon, independently of all sharp partitions. The known tangent estimate b_N≥A_delta^{-1} a_0 L^{-(1+delta)N} implies vanishing for ultra-small bare bands t=a_N^{1+eta}, eta>delta, at fixed period (with physical units fixed). For the original bare-energy window t=a_N epsilon one additionally needs a uniform bound on (a_N/b_N) sqrt(C'_v C'_w), or stronger individual susceptibility controls in that normalization. The known two-sided subexponential estimates on b_N/a_N alone do not suffice. No automatic extension to all gauge-invariant composite two-point functions, increasing retained grids, all physical ray/tensor types or coincident source contacts follows. D01.2 remains held.

Practical next step: pin a fixed retained auxiliary source pair with both rows in the Ball normalized mass disk without refitting, prove restoration of its raw mass contact derivative (at separated supports or via actual known local dilations) and test its mass-tangent susceptibility. Then address the actual bare-energy normalization and the remaining source hierarchy separately.

Exact independent rational replay `check_D01_mass_susceptibility_dec27.py`: 31,030 PASS checks of Pythagorean rational half-overlap blocks, chiral-even mass derivative, squared positive low-band bound, and isolated zero-mode polynomial order. This is a finite algebra consistency check, not the missing analytic source bound.
