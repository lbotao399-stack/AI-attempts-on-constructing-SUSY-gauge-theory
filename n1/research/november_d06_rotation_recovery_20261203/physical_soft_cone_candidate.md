# Actual full mass low-energy/low-momentum mass bound and a paid ultrasoft transverse sector on the physical joint calendar

D06 Issue #300 / PR #303, original Wilson–Majorana, operator Renko6626. Native Dot root analytic derivation, candidate for distinct independent AI review. Input PR303 `000b267d447abd30d1d1c3cb7bfd131cb1ba465d`, frozen D06 `496b64b7c802cf87e13431a8b22630ea45a352a2`. No Codex, score or G edits. Unlike R101's mesoscopic Green result, this estimate reaches genuine physical energies O(a) and lower, but is only a bound and a paid *subsector* of the full angular defect.

## 1. Complete transfer source and a physically accurate long-time covariance comparison

Use original all-AP positive transfer X, strict negative subpole mass, beta=4log(N)/K, a=P/N. In particular R99 `full_mass_candidate.md` blob `39cc3d2109dcb5b1c43fcf38fe2fdc55c2843d4d` §§1,3 (actual complete additive mass insertion A_y, centered before the expansion), R100 `physical_next_candidate.md` `f7a028bb5d77e36a05c471c9fcf75a4f61c7d899` (actual joint transfer distribution of A_0), R78 `compressed_gibbs_heatbath.md` `69cec95f49d52927e6a12e564e7cd27e2de68d43` §2 and native PR53 `critical_mass_subpole_signed_chessboard.md` `f2f17d338387bba7ef075c905fcffe116fae9151` (common good sign/gap, undivided complementary comass). Write C(h)=Cov_mu_r(q_{r,0},q_{r,h}), with exact unnormalized four-dimensional DFT 0<=C_hat(k0,k)<=M_m. On R96 common refined selection M_m=O(beta^{1/3}); or average the per-mass centered kernels after the actual estimate, since the same linear bound on E_m M_m holds (`variance_endpoint_candidate.md` `fe2de8ad9142b770af4af3c92f6054351554e8e0`, final section). No claim on M_m for an unrelated prescribed physical tuned mass.

Let V_s=N^3 and p on the periodic scalar transverse grid. A_p=V_s^{-1/2} sum_y exp(i p.y) A_y. In actual simultaneous X/spin-translation eigenvectors, the exact translation projection multiplies a local matrix element by sqrt(V_s) when its scalar momentum difference matches p, and sets it to zero otherwise (choose sign convention consistent with R100, reversing p is immaterial for symmetric bins). Thus if nu_p^+ is the genuine forward nonnegative gap measure of A_p, and mu^+ is the R100 joint local measure of A_0, then

    nu_p^+(dh)=V_s mu^+(dh,{p}).                                      (1)

It includes equal-eigenvalue transitions at gap zero. This is exact, not an inference from a mesoscopic Fourier packet. For integer 1<=t<N, exact original connected transfer kernel c_A(t,p)=Tr[X^(N-t) A_p^* X^t A_p]/Z>=0 equals the transverse DFT of the complete original distinct-slice log mass Hessian H_N(t,z), by R99. In particular

    c_A(t,p) >= integral exp(-t h) d nu_p^+(h)                        (2)

with backward contributions nonnegative. For each fixed compatible cutoff the actual Fourier source is bounded (norm O(sqrt(V_s))); the positivity argument does not require a uniform bound on that norm.

**Uniform physically accurate long clock.** On the original common good event Gamma, H=gamma5 D is Hermitian nearest-neighbor, norm O(1), inverse norm <=C beta. For a site z use multiplication W by exp(s d(z,u)) in the original common coordinates, with torus graph distance. On any directed hop including AP wraps the ratio differs from 1 by O(s), since distance is 1-Lipschitz. Bounded degree and hopping norms give ||W H W^-1-H||<=C_0 s for 0<=s<=1 by row/column Schur. At s=c/beta sufficiently small, the inverse Neumann bound is ||(W H W^-1)^-1||<=2C beta since ||(W H W^-1-H)H^-1||<=1/2. Therefore every true unconditioned-on-Gamma block on Gamma satisfies ||D^-1_{wz}||<=C beta exp[-c d(w,z)/beta]. No inverse used on Gamma^c. R99(1) and R78 undivided comparison at fixed degree then give

    H_N(t,z) = C(t,z) + sp  if min(t,N-t)>=b_*:=ceil(C_* beta² log(2+beta)),
    c_A(t,p) = c_q(t,p) + sp,   c_q(t,p)=sum_z exp(i p.z) C(t,z).       (3)

Here and below sp is smaller than every fixed power of N^-1, uniformly in endpoints and p, and hence pays V_s or N time sums. The proof is actual signed source restoration, not equality of the physical transfer with a positive Gibbs heatbath. Constants only depend on strict margins/calendar; no m tuning assumption. The contact t=0 is not used.

## 2. True low joint measure bound with no slab-length loss

Choose a fixed smooth real w>=0, w supported in (1,2), integral w>0. For integer b>=b_* with 2b<=N/2, use the discrete real function w_b(t)=w(t/b) on the time circle (support in b<t<2b). Unit-normalized time DFT W_b(n)=N^-1 sum_t w_b(t) exp(-2pi i nt/N) obeys

    sum_n |W_b(n)| <= C_w,       sum_t w_b(t)>=c_w b.                   (4)

For the first, Poisson gives W_b(n)=(b/N) sum_{l in Z} w_hat(2pi b(n/N+l)); use Schwartz decay and sum over all integers. Second is a Riemann sum (b_*->infty). These constants independent of b, N. Hence (3), exact Fourier pairing and (2) imply

    0<=sum_t w_b(t)c_A(t,p) <= C_w M_m+sp,
    c'_w b nu_p^+([0,1/b]) <= sum_t w_b(t)c_A(t,p),                    (5)

because e^-th>=e^-2 on the stated h range. Also the left sum is >=c_w b L_p(2b) for L_p(t)=integral e^-th dnu_p^+. In contrast to summing all central slab times and subtracting contacts, the DFT l1 of this positive time window has no factor b or complete source-read radius.

For 0<=g<=c/b_* choose b=floor(min(1/g,N/4)) with 1/0 interpreted infinity and a harmless fixed adjustment of c to ensure b>=b_*. Then 1/b>=g, b^-1<=C(g+N^-1). Apply (5), including at g=0 and when g is below the discrete thermal clock N^-1. With (1), for any set B of transverse grid momenta,

    mu^+([0,g] x B) <= C (M_m+sp)(g+N^-1) #B/N³.                      (6)

For a transverse cube or Euclidean ball |p|<=k (small k), mesh counting gives #B/N³<=C(k+N^-1)^3. In particular the actual full original joint measure obeys

    mu^+([0,g] x {|p|<=k}) <= C (M_m+sp)(g+N^-1)(k+N^-1)^3.             (7)

This reaches g,k=O(a), with bound O(poly(beta) a^4) on both admitted calendars (P bounded below), strictly beyond the R101 mesoscopic law. It misses two powers a^2 relative to the desired two-gluino physical joint scaling O(a^6) and does not identify the spectrum or give a bound at a^3 for every normalized spatial mode. For a fixed g~a the per-mode clock bound is O(a M_m), not O(a^3). In the common selected or average mass case it is uniform in grid bins, and includes genuine static h=0 weight. With b chosen about t/2, (5) also gives L_p(t)<=C M_m/t+sp for 2 b_*+O(1)<=t<=N/2. Reversal has the corresponding backward clock (Hermitian local A_0 exchanges i,j and p->-p). None of these are microscopic Wilson--Dirac gaps.

## 3. Paid true ultrasoft transverse cell on each physical far annulus

Use the R61 guarded H3 test and original signed pair reduction `near_angular_window.md` `42dd68ec970da91dcce4d638c9515416465b43cd` and R100 original full Hessian in place of C at separated times by (3). Choose the joint physical volume calendar a=(36 3^n)^-1, N=36 3^(2n), P=3^n, so N^-1~a². At the common selection M_m=O(beta^{1/3}) (or the per-mass average), R96 near window T=floor(a^-1/2 beta^(-1/12-eta_0)) is physically paid with quartic-jet test. For b dyadic from cT to O(1/a), write a smooth annular piece of the proper-hypercube averaged angular difference as chi_b(h) psi_bar(ah). It has support O(b)^4 and absolute value <=C_F (a b)^4. Split independently into four axis charts by smooth bounded even partition functions, supported where the corresponding chosen coordinate satisfies |h_i|>=c b, then read the full transfer along that axis, using the nearest periodic lift and reflection and exact all-AP Pin symmetry. The physical support is inside the fixed guard, hence |h_i|<=N/2 eventually on the joint calendar. R99 RHS comparison (3) holds in every chart; each spectral representation uses the actual global local mass distribution for that axis. One may take any such finite partition, and handle positive and negative t by swapping p where necessary; the estimates are absolute, no false pairing of radial angular test with reflected midpoint.

Let G_b=C_G log(1/a)/b (with fixed finite C_G), and choose fixed 0<epsilon<1/3. Define the low transverse frequency radius

    k_soft(b)= b^-1 a^epsilon (a² b^4)^(-1/3)
             = a^(-2/3+epsilon) b^(-7/3).                              (8)

At all stated b, eventually G_b<=c/b_*, G_b>>N^-1 and k_soft(b)>>N^-1, since at the maximal macroscopic b~a^-1 we have k_soft~a^(5/3+epsilon), with exponent <2. k_soft(b) is small (at b near T it is a^(1/2+epsilon) times powers of beta), so (7) applies. For each axis chart, retain the actual forward and reverse transitions with positive gap h_gap<=G_b and |p|<=k_soft(b). For the local Hermitian A_0, the reverse measure is the reflected-in-p forward one restricted to strict gaps, so both are bounded by (7); even gap zero is retained. All spectral e^-time*h_gap and spatial phases have modulus <=1. Its contribution to the original angular pairing, using the original physical a^-2 price, is bounded absolutely by

    C_F a^-2 (a b)^4 b^4 (M_m+sp) (G_b+N^-1)(k_soft(b)+N^-1)^3
    <= C_F (M_m+sp) log(1/a) a^(3epsilon).                             (9)

Indeed the left polynomial factors are a² b^8 times C log(1/a)/b times a^(-2+3epsilon)b^-7. Sum O(log(1/a)) dyadic shells and finitely many charts, paying O_F(beta^{1/3} log²(1/a) a^(3epsilon)) ->0, even with the original complete normalization, and R78 restoration errors sp. This is a genuine physical low-momentum sub-sector removal (no replacement law, local-source continuum only, or angular cancellation assumption). At b~a^-1 it removes all true transverse |p|<=a^(5/3+epsilon) within the physical/log gap window. If g and k are both <=a^(1+delta) with delta>1/2, delta<1, the same simple estimate directly pays that joint core at macroscopic b. We do not assert the whole axial spectral cell with |p|<=O(a) pays. On the fixed P calendar N^-1~a, the mesh/thermal floors prevent this conclusion; keep the zero mode there. This is compatible with the required D10 common joint hierarchy, not a proof of such a hierarchy or a way to ignore volume effects.

Still unpaid: the genuine small physical gap/angular shell weight outside (8), including the mostly physical transverse momentum band up to a times polylogs (larger cutoffs for C-infinity tests) and any diagonal/equal-energy weight there. Even at g~a,k~a bound (7) only gives O(a^4 polybeta), a^-6 physical price misses two full powers. The R100 mesoscopic cone shape does not apply. The actual q covariance or a source-specific relation tying the retained low transfer weight to the physical angular tensor is still required. No full D06, score or G claim.
