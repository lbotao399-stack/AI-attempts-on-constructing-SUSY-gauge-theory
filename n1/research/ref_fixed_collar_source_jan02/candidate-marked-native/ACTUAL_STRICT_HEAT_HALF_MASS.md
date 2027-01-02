# Strict finite heat RP normalization up to the free tuned mass

A direct solution of the uncrossed half-amplitude issue in ACTUAL_HEAT_CONE_CROSSING_LOWER. This proves strict normalization of the actual full raw finite heat RP law for a nonempty mass range containing m_T, without any index-four or physical-gap premise. It does not establish that the prescribed interacting fitted m lies in that range.

## 1. Actual open half Wilson operator

Use the original fixed-C Fock heat quant(e^{T H}) and pairWave(J) from ACTUAL_FIXED_PAIR_RAW_HEAT_RP, §1–2. The two finite half one-particle Hamiltonians in the exact Reflect/Pad.waking decomposition are the spatial compressions H_S and its reflected counterpart. The support S is the actual positive half of the fermion sites. In the doubled fine lattice the elementary gauge plaquettes lie entirely in one closed half or in a shared boundary plane. Their original wilsonWeight factorizes exactly as proved there; no positivity-type hypothesis on c or crossing gauge character subtraction is needed.

Let P_±=(1±Γ)/2 be the onsite chiral projectors on S (different from the spatial half projector). The original Wilson diagonal chiral compression is H_{S,++}=W_{S,+}−1 and H_{S,--}=1−W_{S,-}: the gamma hopping is offdiag and W is the sum of the four covariant Wilson Laplacians 1−(T_μ+T_μ^*)/2. Each full finite direction is nonnegative, since T_μ is unitary, and its half compression remains so. The compressed time direction is a length M=N/2 open chain (no closure across the cut). In each time column its unitary gauge transport and any AP signs are removed by successive unitary rephasing; no loop obstruction on an open chain. Hence its smallest Wilson-Laplacian eigenvalue is

 c_N=1−cos(pi/(M+1))>0,

from the usual sine eigenvectors of the tridiagonal open chain. It follows for EVERY underlying half field, whether regular or not,

 H_{S,++} >= (−1+c_N) I,    H_{S,--} <= (1−c_N) I.

This is a one-particle Dirichlet compression bound, not an assumption about the physical spectrum. All statements hold under the actual half-preserving J antiunitarity (J commutes with spatial projection and Γ).

Let K=e^{2T H_S}, a strictly positive quaternionic Hermitian matrix. Convexity of the scalar exponential on the spectral measure of any normalized upper vector gives

 K_{++} >= e^{2T(−1+c_N)} I.

Applying exactly the same argument to −H_S on the lower vectors gives

 (K^{-1})_{--} >= e^{−2T(1−c_N)} I.

The block inverse identity for positive K then implies

 K_{--}−K_{-+} K_{++}^{−1}K_{+-}
   <= e^{2T(1−c_N)} I.

No operator-monotonicity of the exponential is used.

## 2. Actual real mass pair coefficients

Choose an onsite orthonormal canonical paired basis in both chiral groups, J=[[0,1],[-1,0]] per ordered pair. All whole-pair reorderings are even; the fixed Pf(J occupied) phase cancels against the original linearB reference. For the literal raw two letters L_1=a_1+a_2*, L_2=a_2−a_1*, on the even pair basis (|0>,|12>) their product is exactly

 L_1 L_2 = [[−1,−1],[1,1]].

Indeed its action on either basis vector is −|0>+|12>, and it squares to zero. The original centered real mass insertion, after extracting its positive common scalar, is 1−m L_1L_2 on each upper pair (C=J), 1+m L_1L_2 on each lower pair (C=−J). Thus the physical upper occupied bra and lower empty bra have mass-deformed coefficients (vacuum,full)

 upper: (−m,1−m),   lower: (1−m,−m).

This also independently recovers the exact T=0 upper raw covariance +2J and lower −2J, fixing the physical raw sign. The pair seed in this order is (1,1) on each pair. The actual quant(e^{T H_S}) transforms it into the exterior pair wave of KJ by quaternionic covariance e^{T H_S} J e^{T H_S^T}=KJ, as in the original full heat dictionary. The original half seed in Reflect/Initial is this same pair wave on the half, with just the fixed reference phase. The discarded centered scalar e^(6m times actual number of sites) is positive; it never changes a sign.

The half amplitude G_m is an exact finite sum over occupied complete canonical pairs Q: coefficient Pf((KJ)_Q) times the relevant product of mass-deformed vacuum/full weights. Other occupation sets have zero bra coefficient. Write r_±=rank P_±. For 0<m<1, put a=m/(1−m), b=(1−m)/m. Expanding the Pfaffian with the diagonal pair addend proves exactly

 G_m=(1−m)^(r_+/2)(−m)^(r_-/2)
       Pf((K−aP_+−bP_-)J)/Pf(J),

in the consistent canonical orientation (or the same positive fixed seed/reference factor in any original ordered basis). The Pf expansion has no extra factorial: each selected diagonal pair removes that pair, with even complete-pair shuffle. At m=0 the expression is interpreted as its polynomial extension, which is the positive Pf((KJ)_{++})/Pf(J_{++}). Every principal Quaternionic positive compression has positive normalized Pf by continuous deformation to the identity and the exact Pf square identity.

For m<0 all four displayed mass weights are strictly positive; the actual paired sum and positivity of each principal normalized Pf give G_m>0 directly.

## 3. Strict positivity for the genuine half integral

Define m_half=(1+e^{2T(1−c_N)})^−1. For 0<m<m_half, a<e^{2T(−1+c_N)}, b>e^{2T(1−c_N)}. Thus the upper block U=K_{++}−aI is positive definite and the lower Schur complement of K−aP_+−bP_- satisfies

 K_{--}−bI−K_{-+}U^−1 K_{+-}
 <= K_{--}−K_{-+}K_{++}^{−1}K_{+-}−bI
 <= [e^{2T(1−c_N)}−b] I <0.

We used U<=K_{++}, the inverse order, and the exact bound of §1. In particular the full quaternionic matrix is invertible; the half Pf is real and nonzero on this full interval. Since G_0>0 its real polynomial continuation is strictly positive for ALL actual half fields in that interval. Explicitly, putting u=e^{2T(−1+c_N)}−a and l=b−e^{2T(1−c_N)}, the determinant block factorization gives

 G_m >= [(1−m)u]^(r_+/2) [m l]^(r_-/2)>0.

This is a genuine pointwise lower bound uniform over the half fields at fixed N,T,m, although its size may be extremely small. The real m_T=(1−tanh T)/2=(1+e^{2T})^−1 satisfies m_T<m_half because c_N>0. For T=0 the pair polynomial itself has the exact zero at m=1/2 and the inequality is interpreted on m<1/2; our intended T>0.

Return to the *same* actual full gauge Haar and literal doubled Wilson cutoff. On the fixed shared boundary the uncrossed half factor is the product of the half mass/seed/heat amplitude G_m and actual nonnegative gauge half weight; the reflected term is its conjugate in the original cone. For boundary values sufficiently close to identity, the half gauge weight is strictly positive on a nonempty open set of half fields (all original c(1)>0, c continuous). Shared boundary weight is also positive on a nonempty open set. Because G_m>0 on every half field, its integral is strictly positive, not merely based on a single flat evaluation or assumption of no cancellation. The un-crossed integral is the integral over the shared boundary of this squared half amplitude with nonnegative boundary weight. It is strictly positive. The exact Dyson cone lower of ACTUAL_HEAT_CONE_CROSSING_LOWER gives strict positivity for the complete finite heat partition with its physical real mass and all cross heating restored, for all real m<m_half. This uses the original Haar factorization and retains the same centered scalar, no new gauge measure.

The complete normalized finite heat reflection form is consequently well-defined and positive at every fixed N,T in this range, in particular at the tuned free m_T, with arbitrary physical smooth IsCutoff as in the literal original definition. No finite mass nonzero selection by polynomial root avoidance is necessary in this range. The small extension m_half−m_T is controlled by the time Dirichlet c_N and does not cover a general interacting fit. The actual fitted mass could be larger; its normalization and all-depth matching are still separate. No claim of strict current Lean replay, a physical mass gap, or reference-read score.
