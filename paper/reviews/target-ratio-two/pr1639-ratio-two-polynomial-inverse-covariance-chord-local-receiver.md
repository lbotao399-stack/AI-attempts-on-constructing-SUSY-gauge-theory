# Actual polynomial-inverse Gaussian forest receiver: finite coarse reads, all covariance chords, and native cover cost

Companion to actual hard-ratio-two Gaussian forest 11:51:26, fixed-extra-six derivative 11:54:11, and finite coarse read covariance chord Taylor SHA2f0bbe9. This source is a receiver on the actual normalized real full-fiber chart once a uniformly gapped finite-range Hessian at a finite-read proof center is constructed. It works on varying backgrounds; no global gauge choice, flat reference covariance, or physical independent noise is imposed.

## 1. Finite polynomial inverse as the true comparison covariance

Let H(b) be the actual symmetric real Hessian of the same original action with respect to the centered free coordinates, including all actual crossing terms. Assume cI <= H <= CI on the complete chart and H_{uv}=0 when physical d(u,v)>r0, with fixed r0 and fixed bounded coordinate density. Each coefficient depends only on the genuine finite b-read neighborhood of u,v of radius U; U includes the proof-center construction and all gauge/frame paths. Choose a=1/C, K=I-aH, q=1-c/C<1. For integer R,

    C_loc = a sum_{k=0}^{R-1} K^k, E=K^R, C_true=H^-1=C_loc+Delta,
    Delta=C_loc sum_{h>=1} E^h.

C_loc is symmetric positive with aI<=C_loc<=c^-1 I (K nonnegative in operator order). Every entry is a finite polynomial of actual H and has genuine b reads within radius U+R r0 of its endpoints. Do not expand E into absolute paths of K: preserve its numerical matrix multiplication/cancellation as a single finite-read coefficient. Its support radius R r0 and norm q^R give

    sup_u sum_v exp(mu d(u,v)) |E_uv| <= C (1+R)^4 e^{mu R r0} q^R,
    sup_u sum_v exp(mu d(u,v)) |(C_loc)_uv|
      <= a C sum_{k>=0}(1+k)^4 e^{mu k r0}q^k <= C_mu.

Same columns. Here choose mu>0 with mu r0< -log q. These estimates depend on actual matrix operator bounds, not on a nonexistent absolute contraction of the elementary signed matrix K. Expanding Delta only into products C_loc E ... E now gives genuine numerical path labels, an absolutely summable weighted row/col norm tending to zero exponentially in R. Finite b reads and all intermediate path endpoints are retained with each path. C_loc itself can be kept whole as one finite-read matrix entry, with no omitted physical branch.

## 2. Native support cost including finite comparison marginal

Choose a deterministic cover lattice of side b_cov >= C1(U+R r0+1), fixed before evaluation. A radius U+Rr0 read neighborhood is covered by O(1) b_cov-boxes; the same is true for each E path step and for one C_loc coefficient. Actual finite read sets may be smaller; this estimate suffices for an explicit complete roster. For a primitive component X with m labels and at most Cm free coordinates, the entire C_loc[X,X] depends on the union of these windows attached to X, costing at most C2 m cover boxes. There is no |X|^2 cover loss: every entry's reads lie in the same per-endpoint neighborhood. At a tree forest point C_loc,t=C_loc ∘ T is exactly SPD with the same uniform bounds by Schur multiplier positivity and T diagonal one. The broad independent Gaussian domination and coordinate Hermite estimates therefore apply to its marginal. The base density is a genuine function of this finite union of b reads (all interpolating T entries are mathematical parameters).

For edge E or C_loc, add the complete read neighborhoods to the path support; each edge contributes O(1) boxes, and genuine endpoint displacements sum to the path length. For desired fixed cover exponent A, pay e^(C2 A m) on the base components and a factor e^(C2 A) at each covariance tail step, together with a strictly smaller physical exponential path rate. The tail weighted row sum is still O(R^4 exp(-c'R)). The fixed base component factor is affordable by g-small primitive weights; for root hits at a cover box reached only through the expanded finite windows, there are at most C b_cov^4 possible primitive or coordinate roots inside that box + constant-size box neighborhood. Thus the rooted hit estimate has at worst the explicit factor C b_cov^4 (and fixed polynomial local derivative constants if used). One needs b_cov^4 g ->0; U,R=O(log(1/g)) suffice. If the required prior fitted cover unit cannot be enlarged consistently, this is a separate finite-demand compatibility premise, not a proof at the old fixed cover scale. In particular an arbitrary unscaled fine-volume exponential e^{A R^4} is NOT paid.

## 3. All-order analytic covariance density chords, exact local coefficients

For each finite actual overlap forest component, interpolate the normalized Gaussian density with covariance C_loc,t+s Delta_t. For |s| in a disk slightly larger than one the precision and determinant (analytic branch continued from s=0) exist: Delta_t has small operator norm by positive Schur multiplication and the base gap a. Taylor at s=0 gives the exact density at s=1, with m repeated offdiagonal or diagonal covariance directions divided by m!, using 1/2 sum_{uv} Delta_t,uv partial_u partial_v. Original forest derivatives are unchanged at every s: their original physical edge factors are actual C_true entries, separately split into C_loc and path coefficients. The added chords stay inside the already chosen forest component because T is block diagonal there. Retain each Delta entry's full path label from Section 1, hence its finite b support.

If original tree endpoints have multiplicity alpha_i and extra chord endpoints beta_i, the Hermite L2 bound for the density derivative at s=0 is at most

    a^{-(|alpha|+|beta|)/2} sqrt(prod_i (alpha_i+beta_i)!)
    <= C^{|alpha|+|beta|} sqrt(prod alpha_i!) sqrt(prod beta_i!).

The latter per-coordinate binomial bound preserves original unordered-child factorial cancellation. Choose fixed K0 with sqrt(k!) <= K0^k E|G|^k, G standard real normal. This follows from the explicit gamma moments (or Stirling with fixed multiplicative base). Assign independent mathematical G_i to each existing Gaussian coordinate. Let B_uv denote the positive absolute sum of full Delta path coefficients including all fixed derivative, cover, endpoint and spare path weights. The row and column sum d_R tends to zero exponentially as in Sections 1–2. The absolute sum of all ordered extra chords with the exact 1/m! factor is bounded by

    E exp(C3 sum_uv B_uv |G_u G_v|)
       <= E exp(C3 d_R sum_i G_i^2) <= exp(C4 d_R |X|).

This includes diagonal chords and repeated labels. No covariance path is treated as new Gaussian variable or new physical factor, and there is no total-degree factorial deficit. A hit in a tail path/its auxiliary window is paid by marking one occurrence, canceling its m! against the choice of occurrence, retaining its actual endpoints and the spare weighted coefficient. Under the resulting diagonal Gaussian domination the additional |G_u G_v| moment is uniformly bounded (also u=v). Ordinary planted tree root hits then apply, and the window-root factor b_cov^4 is explicit. Original forest connectors use the accepted cut-edge planted tree argument. The absolutely summable Taylor expansion justifies integrating the actual local product against the density: the L2 absolute sum times the same broad independent local product majorant is finite. The summed represented real coefficient equals the original normalized Gaussian expectation exactly, not just up to a small stationary truncation error.

This representation yields literal finite b-read supports for each coefficient when the physical nonlinear primitives themselves are evaluated at the finite-read proof center. Any discarded physical stationary force is instead retained as the actual local linear primitive at that center. All physical normalizer, chart cutoff, collar restoration and Haar factors are unchanged and the selected action is not re-fitted. The coefficient expansion is real in the physical b and beta parameters; the scalar s is mathematical. It is NOT by itself a physical complex beta continuation. A fixed six-derivative norm also needs genuine b derivative coefficients of the actual finite-read center and H with suitable summed weighted rows; the finite cover identity does not prove those norms for arbitrary gauge selection charts. Exact gauge covariance of the received physical chart is likewise a separate donor. No full native hard coarse-owner or continuum gate claimed.
