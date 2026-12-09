# Local original electric Casimir: transfer-gap bound and recovered two-frequency UV spectrum

D06 / Issue #300, PR #303, original Wilson–Majorana; Renko6626, native Dot Astra r98_casimir, independent audit required. Input c03e89f741c884536a8ded7adde2dd4b97a318fc. Same all-AP strict-subpole fixed/joint calendars as R94/R95. Use at its independently audited scope the frozen Casimir note Git 27e509634686f54d7b2d66e5c62d047a2bfbad98, SHA256 8248063b660a35f5e5c7037fb700194266ea1140805f9ed0ae309753f32b68bf. Strong prerequisite is R95 one-face (not only cell-sum) two-point estimate: actual_quantitative_maxwell Git 501831e0ab5fa1987532bb0e93731e3199a712a7, §4. These conclusions concern the *original many-body transfer gaps seen by a one-link electric observable*. They do not apply to the gluino mass source or imply a physically normalized interpolating-field, angular or energy-gap theorem.

## 1. Exact separated midpoint sewing and domains

Let direction 0 be the transfer direction and fix one spatial link e at direction i and a spatial position independent of N; identify that link on different time midpoints by translation. Denote by X=K^{1/2} C K^{1/2} the **original physical positive midpoint step** on the complete Gauss-projected Hilbert space, Fock untruncated. Here C in the factorization is the bounded positive site/matter factor at this finite cutoff, not the Casimir. Write C_e=j_e(j_e+1) and A=C_e/beta−cI, c=Tr[(C_e/beta)X^N]/Z, Z=Tr X^N. Thus A is a centered selfadjoint electric multiplier, generally unbounded at a fixed finite cutoff. All C/Gauss/source normalization pins are as in the prerequisite. No assumption that A commutes with X. For each 0<=t<=N write c_N(t) for the centered autocorrelation in original trace units.

For t=1,...,N−1 the two cuts are distinct, including adjacent cuts. With bounded truncations A_J=(C_e/beta)1_{j<=J}−cI (same c),

    c_N(t)=lim_J Z^-1 Tr[A_J X^t A_J X^{N−t}]
          =omega[(T_{1,beta}(p_0)−c)(T_{1,beta}(p_t)−c)].                 (1)

Here p_t is the temporal plaquette on cut t attached to the translated e; T1 is the original signed one-plaquette kernel ratio in §2 of the prerequisite. In the cyclic product each cut's K^{1/2} A_J K^{1/2} is a central link multiplier on this link tensored with the unchanged electric factors elsewhere. As the cuts differ, two *different* full temporal kernels are modified even at t=1; they can share endpoint spatial links but nothing has been factorized in the ensuing integral. Because the representation-dimension weighted Fourier coefficient sums with any fixed polynomial power of j are finite for fixed beta (Taylor tensor powers have j<=n/2 and factorial coefficients), each modified centered kernel tends uniformly to its derivative kernel. The original electric factor on a compact configuration space has a strictly positive minimum at this fixed volume/cutoff. This proves the signed integral limit (1), retaining all spatial, Fock and Gauss factors and the original denominator. For t=0 the thermal joint spectral moment is nu(A²) with T2 instead; it is not defined by the product in (1).

To justify the spectral reading with unbounded A, fix N and beta before any limit. A K^{1/2} is bounded: the electric convolution eigenvalue's square root decays faster than any inverse power of the selected spin by the factorial character bound, and finitely many other link factors at fixed N have bounded norm. By diagonal spectral calculus K^{1/2} maps into dom(A), hence so does X. Every eigenvector i of X with eigenvalue lambda_i>0 is in dom(A); with the actual positive site factor strictly positive at finite cutoff and all electric coefficients nonzero, X has no kernel on this physical space (native R90). Equivalently retain the positive support if accompanied by proof of no spectral mass on the complementary domain. For i of positive eigenvalue, A_J i→A i in norm. Moreover sum_i p_i ||(A−A_J)i||²→0 by trace dominated convergence from nu((C_e/beta)^2)<infty, p_i=lambda_i^N/Z. Explicitly the error squared is the decreasing tail of the nonnegative electric second moment in the thermal state; this uses no commutation with X. For 0<=t<=N and positive i,j,

    lambda_i^{N−t} lambda_j^t/Z <= (1−t/N)p_i+(t/N)p_j.

The squared matrix-element seminorm of the error with these weights is therefore bounded by the same thermal error using selfadjoint symmetry. Cauchy–Schwarz passes the squared norms to the limit and proves, including endpoints,

    c_N(t)=sum_{i,j} p_i (lambda_j/lambda_i)^t |A_{ji}|² >=0.              (2)

At t=0 or N this equals nu(A²), not the squared *signed-integrand* mark. This handles domain, convergence and genuine thermal centering before obtaining a positive gap-pair measure. The signed path integrand need not be positive anywhere.

## 2. A uniform bound for original low-transfer-gap spectral weight

Write delta_N=beta^-1/8 and use shortest displacement t_ast=min(t,N−t). By (1), the exact T1 relation to the temporal face deficit, R84/R95 uniform moments and signed restoration just as in the static note (its proof of (5) never uses same-time geometry on the path side), for 1<=t<=N−1

    |c_N(t)−(3/8) P_{0i,0i}(t_ast,0)^2| <= C delta_N.

In particular 0<=c_N(t)<=C[(1+t_ast)^-8+delta_N]. Opposite temporal orientation changes no autocorrelation. At zero c_N(0)=3/32+O(delta_N) by T2 in the prerequisite. These bounds are uniform in the declared strip. Define a *forward* nonnegative original pair measure on r in [0,1] by putting mass p_i |A_{ji}|² at r=lambda_j/lambda_i for lambda_i>lambda_j and including **all** equal-eigenvalue pairs at r=1. Each repeated eigenvalue is interpreted in full Hilbert–Schmidt blocks. For 0<=g<=1,

    sum_{|log(lambda_i/lambda_j)|<=g} p_i |A_{ji}|²
       <= C [g^8+N^-8+beta^-1/8].                                      (3)

Indeed take an integer t between 1 and N/2 comparable with min(N/2,1/g), with g=0 choosing floor(N/2); choose a floor so gt<=1. On the indicated *ordered* pairs, including both orientations and the diagonal, (lambda_j/lambda_i)^t>=exp(−gt)>=e^-1. Bound (2) below by that restricted contribution. The two fixed calendars have even N; the floor version works for the bound for either parity. The exponent and the additive error refer to this dimensionless microscopic normalized electric source, not a gap for marginal j against an independent Hamiltonian.

## 3. Explicit weak limit of the whole original forward pair measure

For each fixed integer t>=0 the backward term in (2), from lambda_i<lambda_j, is <=c_N(floor(N/2)) once t<=floor(N/2). In fact swapping i,j rewrites it as the positive sum of p_i r^{N−t}|A_{ji}|² over strictly forward pairs r<1, and r^{N−t}<=r^{floor(N/2)}. The same midpoint estimate bounds all equal-energy weights if one chooses to exclude them. Since c_N(floor(N/2))→0, the t-th moment of the forward measure converges to

    m_t=(3/8)[delta_{t0}−P_{0i,0i}(t,0)]².                              (4)

For t=0 use the actual second-moment normalization and P_{0i,0i}(0)=1/2. This proves (4) at the level of the *original physical many-body eigenweights*, not only a substitute transfer kernel with similar numerical correlations.

Take the infinite cubical symbol of R94 projection P=wedge(omega) contraction(conj omega)/sum|omega|², omega_mu=exp(ik_mu)−1. For a diagonal face component the numerator is d_0+d_i where d_l=4 sin²(k_l/2). Set p=(k_1,k_2,k_3), D_s=sum_{l=1}^3 d_l(p), E(p)=2 asinh(sqrt(D_s)/2), cosh E=1+D_s/2. The Fourier transform at zero spatial displacement of the complementary component is

    delta_{t0}−P_{0i,0i}(t,0) = ∫ w_i(p)e^{−E(p)|t|} dp/(2pi)^3,
    w_i(p)=(D_s(p)−d_i(p))/(2 sinh E(p)).                              (5)

Indeed 1−P=(D_s−d_i)/(2cosh E−2cos k_0); the Fourier coefficients of its inverse denominator are exp(−E|t|)/(2sinh E) by summing two geometric series for E>0. The zero at p=0 is measure zero, with w=O(|p|); the temporal integration is legitimate by nonnegativity/absolute integrability of the bounded Fourier symbol. This identity incorporates the lattice contact 1 at t=0 and gives ∫w=1/2.

Consequently the nonnegative measures on r in [0,1] converge weakly to the pushforward by r=exp(−E(p)−E(q)) of

    (3/8) w_i(p)w_i(q) dp dq/(2pi)^6,        p,q in [−pi,pi]^3.          (6)

Their mass at moment 0 is bounded; polynomials are dense on the compact r interval; (5) gives every moment in (4), so there is no missing atom at r=0 or 1. In dimensionless g=−log r the weak limit is supported on [0,2 arcosh 7]. It is an explicit **local two-frequency lattice-Maxwell spectral law**, not a two-particle assertion about individual Wilson–Majorana eigenstates. Every frequency and coefficient is determined by the original normalized observable in the cutoff limit, independent of mass choice in the strict strip.

For small g>0 the limiting mass on [0,g] is asymptotic to g^8/(107520 pi^4): at small p=r n, E(p)=r+O(r³), w_i(p)=r(1−n_i²)/2+O(r³) uniformly, and the angular integral of (1−n_i²)/2 with measure dOmega/(2pi)^3 is 1/(6pi²). Rescale p,q by g and apply dominated convergence on a bounded ball since E only vanishes at p=0. The two positive radial variables give ∫_{x+y<=1}x³y³ dx dy=1/1120. The factor (3/8)(6pi²)^−2/1120 is as claimed. This is a statement about the *limiting* dimensionless spectrum; it does not give a relative power-law asymptotic at g~a on the original finite regulator. At such a physical gap only (3) is obtained for this electric channel. No corresponding scalar mass-source bound, no physical a-price for H3, no D10 or tuned-trajectory conclusion.
