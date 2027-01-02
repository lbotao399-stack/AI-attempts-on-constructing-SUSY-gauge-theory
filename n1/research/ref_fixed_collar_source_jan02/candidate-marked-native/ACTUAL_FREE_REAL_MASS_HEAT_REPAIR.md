# Exact free real-mass repair of the actual finite heat read and toron pressure test

This addresses the free conditional nonuniformity of ACTUAL_FREE_HEAT_NONUNIFORMITY.md by the real onsite mass allowed in the intended finite-heat Step05. It uses the direct literal finite heat RP/mass source in ACTUAL_FIXED_PAIR_RAW_HEAT_RP.md. It is not an interacting selected-mass result, equality of effective gauge histories, or score certificate.

## Exact mass insertion and free inverse

Let T>=1 be the original native Fock time, tau=tanh T, and let
    m_T=(1-tau)/2.
The actual raw insertion exp[-m_T/2 sum_x(B_+(x)+B_-(x))] changes the literal complete Gaussian of the raw heat receiver to C_t(D_T−m_T I), with the common centered scalar exp(6m_T N^4). This does not change the genuine heat auxiliary factor or the Wilson/cutoff law. In particular the conventional massive operator parameter corresponding to (D_T−m_T I)/(1−m_T) is negative, −m_T/(1−m_T), and that optional rescaling would carry its own field and Pf factors; no such rescaling is made here.

At the free background, actual all-AP p, b=−1+sum u, s_i=sin p_i, lambda²=b²+|s|², f=tanh(T lambda)/lambda. The exactly tuned inverse is
    D_T−m_T I = (a'_T I+i f gamma.s)/2,
    a'_T = tau+b f,
    (D_T−m_T I)^−1 = 2(a'_T I−i f gamma.s)/(a'_T²+f²|s|²).
At p=0 a'_T=0 exactly (the literal all-AP finite lattice excludes p=0). For all p real and T>=1, if b>=0 then a'_T>=tanh(1)>0. If b<0, sum u_i<1 hence every centered |p_i|<pi/2; |s|>=2|p|/pi and f>=tanh(1)/sqrt(53). Thus there is a constant independent of T,N so that ||(D_T−m_T I)^−1||<=C/|p| for all actual AP p (the b>=0 case uses |p|<=2pi). No other zero or physical spectral gap is assumed.

For each fixed half-integer AP q, p=2pi q/N and a=ell/N, lambda=1+O(|p|^4), b=−1+O(|p|²). The derivatives in lambda of tanh(T lambda)/lambda are uniformly bounded for lambda in a fixed real neighborhood of 1 and all T>=1 (T^r exp(−cT) bounded). Hence a'_T=O(|p|²) uniformly and f->1 whenever T->infinity. With k=2pi q/ell, the physical normalized covariance symbol satisfies
    −a (D_T−m_T I)^−1 C_t^−1 -> 2i gamma.k C_t^−1/|k|².
The uniform bound a||inverse||<=C/|q| proves the same limit for disjoint smooth AP smearing by alias-dominated convergence as in the earlier free diagnostic. This is true for *any* T->infinity, even the actual T=o(log N); the uncorrected exponentially small scalar mass need not be smaller than lattice momentum. All fixed separated free ordered words follow by finite Wick sums with this same covariance and the common physical normalization. Same-site contact/composite counterterms are not inferred from that separated result.

A real adjustment delta_N=o(a) of m_T (if the integrated finite heat partition polynomial has a root there) changes the inverse by a relative operator correction o(1) uniformly over the AP grid: the just-proved max inverse is O(N), so the Neumann inequality applies. This preserves the free limiting result while permitting a strictly positive finite RP partition at a root-avoiding mass. It does not establish compatibility of such adjustment with an actual interacting fixed response.

## Complete mass-tuned toron ratio

Use the actual flat toron test of ACTUAL_FLAT_TORON_PRESSURE_AND_COMPLETE_WEIGHT.md. Positive half holonomy i sigma_3 vs identity, reflection inverses; diagonal temporal AP unchanged and offdiagonal charged colors become periodic, neutral unchanged. Fine Wilson/cutoff factor is identical. With fixed spatial AP p, put S=sum_spatial u, w=sum_spatial sin² p_i, r²=1+w, x=cos p4. Then b=S−x, lambda²=S²+r²−2Sx. The tuned spin Pf factor is
    G_T(x;S,w) = (tau+(S−x)f)^2 + f²(1+w−x²),   f=tanh(T lambda)/lambda.
The positive normalized spin determinant root of D_T−m_T I is G_T/4. It is positive on the actual flat spatial AP modes (their spatial sine vector never vanishes for even N); no zero arises when varying m from 0 to m_T, fixing the same absolute Pf sign. The complete original auxiliary heat factor per spin/color/mode is 4 cosh²(T lambda). Thus the full mass-tuned scalar factor is exactly G_T cosh²(T lambda), not merely G_T. The centered mass exponential cancels between the four glued entries.

At (S,w)=(0,0), lambda=1 for all x and G_T=2 tau²(1−x). For small real S,w and x in a fixed neighborhood of [-1,1], lambda has a uniform positive lower bound; for every fixed derivative order tanh(T lambda)/lambda and its derivatives are uniformly bounded for T>=1 (the positive-real-strip exponential estimate). Therefore for S,w small, uniformly in T, partial_x G_T is bounded above by a negative constant throughout [-1,1+epsilon], by the exact base derivative −2 tau². G_T(1)>0 for w>0 and small S, and G_T at 1+epsilon is negative for sufficiently small S,w, so there is exactly one real root x_*(T,S,w)>1 in that interval. At the base point, partial_S G=0, partial_w G=tau², partial_x G=−2tau², so by the uniform implicit function estimates (second derivatives bounded, denominator bounded away from zero),
    x_* = 1 + w/2 + O((S+w)^2).
For actual small spatial p, S,w=O(|p_sp|²), hence omega_*=arcosh x_* = |p_sp|(1+O(|p_sp|²)) uniformly in T>=1.

The quotient
    G_T(x)/(x_*−x) = − integral_0^1 partial_x G_T(x_*+v(x−x_*)) dv
is uniformly positive and has bounded derivatives of each fixed order on all real x∈[-1,1], uniformly in that small spatial neighborhood and T>=1. Its log is regular. Away from that neighborhood, the actual real compact momentum set and T∈[1,infinity] give a uniform positive lower bound on G_T: if s=0 with nonzero spatial p, some p_sp=pi, b>=1, and the scalar term cannot vanish; otherwise the imaginary-vector norm contributes positively. All fixed derivatives in temporal momentum remain uniform by the actual Wilson band. Thus the temporal AP/P sums of log regular factors differ by O_k(N^{1-k}) per spatial mode (Fourier integration by parts), and summing the N³ spatial modes gives o(1) for k>4.

The remaining singular factor is exactly x_*−cos p4, with Chebyshev product ratio periodic/AP = tanh²(N omega_*/2) in each charged color. Small spatial S implies N omega_*>=c|q_sp| on centered AP coordinates; for fixed q_sp, N omega_*/2->pi|q_sp|, uniformly over T>=1. Two charged colors double the log and neutral cancels. Summable exponentials dominate the log product, yielding
    product_{q in (Z+1/2)^3} tanh^4(pi|q|).
Finally the complete cosh²(T lambda) factor has AP/P log-product difference o(1) on the actual T=o(log N) sequence: log cosh(T lambda)=T lambda−log2+log(1+e^{−2T lambda}); fixed-order temporal derivatives of the remainder are bounded uniformly in T>=1, the first term has derivatives O(T), and Fourier estimates summed over N³ spatial modes suffice. Hence the **complete mass-tuned finite heat toron ratio** tends exactly the earlier raw sign toron ratio (strictly between zero and one), unlike the unmodified finite heat ratio which tends 1. This repairs that free relative scalar diagnostic and the free physical inverse simultaneously. It is not equality of the full interacting gauge marginal; the auxiliary pressure remains present and its local gauge coupling and irrelevant parts still require actual same-history compensation.
