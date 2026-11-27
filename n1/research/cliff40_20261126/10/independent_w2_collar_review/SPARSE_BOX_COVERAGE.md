# Aggregating the sparse weighted curvature section

Use the vertex potential V from WEIGHTED_CURVATURE.md. In particular sum_x V(x)=5 sum_P d(P) for positive plaquette defects. Throughout this note V is a deterministic potential for a configuration; no sign-population or Wilson probability estimate is made.

Partition the periodic lattice into disjoint lattice boxes Q. W_Q is the scalar Neumann Wilson Laplacian with an internal undirected bond contributing |f(x)−f(y)|²/2. For lambda>0 let G_Q(x,x)=[(W_Q+lambda I)^(-1)]_{xx}. For f=|psi|, weighted pointwise Cauchy–Schwarz gives exactly

    |f(x)|² <= G_Q(x,x) [<f,W_Q f> + lambda ||f||_Q²].

The local diamagnetic bound holds even across the original AP seam (unitary transport). Internal bond energies across all boxes sum to no more than the full gauge Wilson W. If V <= v0 + V_sp with V_sp>=0, put

    eta = max_Q sum_{x in Q} V_sp(x) G_Q(x,x),
    kappa = v0 + lambda eta.

Then the exact local criterion gives M_V <= eta W + kappa I. It has no global L1 cap. It permits separate pockets in arbitrarily many boxes as long as their individual capacity sum is bounded. A verified exact finite G is stronger than replacing it by an assigned global threshold. This is a sufficient orientation certificate along a fixed-mass link path, with the same D(-a) anchor as WEIGHTED_CURVATURE.md: eta<=2(1−a), kappa<−2am−m² for -a<m<0.

For a simple cutoff-uniform construction, partition each axis into intervals of sides between ell and 2ell (use floor(N/ell) intervals and distribute the remainder). Set lambda=ell^(-2). The reflected extension of a box to a periodic rectangle with side lengths 2 length_j multiplies its scalar squared norm and energy by 16, and includes seam bonds with zero difference. On that rectangle use lambda0=(4ell)^(-2)<=lambda and the periodic diagonal resolvent. The symbol is at least 8|k|²/(4ell)^2 and the volume at least (2ell)^4. Summing sup-norm shells j<=2ell gives G_periodic <= ell^(-2)[1+10 sum_{j=1}^{2ell}j]<=31. Thus G_Q(x,x)<=496 via the point evaluation inequality. This optional worst-case constant is quite loose; exact local G is the intended capacity. Cubes known to divide the period give the sharper same-shape reflection factor 48.

Take a=1/2, v0=0 and theta=eta<=1. With ell=ceil(sqrt(2 beta/b)), the leakage kappa<=ell^(-2)<=b/(2 beta) is eventually below b/beta−b²/beta² at m=−b/beta. Put in each box interior (separated from boundary by at least two links) a pair of small rotations around distinct axes, supported on two links and continued to an AP-safe flat reference at that negative mass. The smaller bound 496*60d<=1 on their shared capacity is achieved for a constant d independent of N and beta; by using exact G this artificial worst-case threshold can be relaxed without changing the argument. The supply is proportional to the number of boxes, order N^4/beta² for beta~constant log N, not just a finite number of sparse defects. Pointwise curvature spikes do not need to vanish. This does not prove that a configuration drawn from Wilson measure admits such a sparse decomposition or deforms within this cap.

A contrasting necessary density bound for this specific form certificate: take flat reference with identity temporal gauge, then choose K isolated spatial links at pairwise separation sufficient that their incident plaquettes do not overlap. Rotate them in the adjoint representation by fixed small op distance d, with alternating axes allowed. Then sum V=30d K. The uniform-density AP plane-wave spinor psi(x)=exp(i pi t/N) v / sqrt(N^4) has kinetic energy at most 1−cos(pi/N)+(d²/2)K/N^4 (only perturbed spatial bonds can add energy). Thus M_V<=eta W+kappa I would force

    (30d−eta d²/2) K/N^4 <= kappa + eta [1−cos(pi/N)].

For fixed d>0 and eta<=1, density K/N^4 much larger than beta^(-1) violates kappa=O(beta^-1) at physical logarithmic running even when K/N^4 goes to zero. For example an array of isolated links at spacing floor(beta^(1/8)) has density of order beta^(-1/2). This is a concrete failure of this condition, not a claim of a Pfaffian zero or negative sign. The first criterion above is not optimal in beta. The mean-zero criterion below closes this scale gap for sufficiently regular sparse arrays; arbitrary arrangements and typical Wilson fields are still open. Forest/cycle or bounded-history laws do not give the requisite box form capacity.

## Mean-zero improvement: optimal density scaling for this sufficient certificate

For each box Q set `P_Q=1 1*/|Q|` and `G_Q^0=(W_Q+P_Q)^(-1)-P_Q`. It is the inverse on the mean-zero subspace and vanishes on constants. Apply point evaluation to `f-avg_Q f`, then use `|f(x)|²<=2|f(x)-avg_Q f|²+2|avg_Q f|²`. This gives

    |f(x)|² <= 2 G_Q^0(x,x) E_Q(f) + 2 ||f||_Q²/|Q|.

The same matching local diamagnetic argument yields a second, independent capacity test

    eta = 2 max_Q sum_{x in Q} V_sp(x) G_Q^0(x,x),
    kappa = v0 + 2 max_Q sum_{x in Q} V_sp(x)/|Q|.

The massless, zero-mode-removed periodic diagonal Green function of the reflected rectangle is bounded by `ell^(-2) 10 sum_{j=1}^{2ell} j <=30` by the same shell estimate. Reflection preserves the mean, so `G_Q^0(x,x)<=480`. The exact diagonal bound may be far smaller and can be calculated on the actual box.

For two perturbation links in each box as above, place fixed small rotations with `d<1/(2*480*60)` and support a distance at least two from box boundaries. Then `M:=sup_Q sum V <=60d` and `eta<1`. On `m=-b/beta`, choose `ell=ceil((4M beta/b)^(1/4))` (and large enough to fit the pocket). Then `kappa<=2M/ell^4<=b/(2 beta)`, hence the fixed-mass path passes for all sufficiently large beta. There are order `N^4/beta` such disjoint boxes. This matches the necessary beta^-1 density scaling derived from the AP plane-wave witness, up to constants, for this explicit quasiuniform sparse family. It does not certify all configurations with that global density.
