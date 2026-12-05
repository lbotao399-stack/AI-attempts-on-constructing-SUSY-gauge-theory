# C02 candidate: volume-uniform marked locality of the actual first overlap lift

Input: main a905311353a44b5a1f2ada90d032f6bf88018248, map 1.6.0. Use
the existing gauge collar and the actual Q in [uv20_exact_blocking.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a905311353a44b5a1f2ada90d032f6bf88018248/n1/research/overlap_adjoint_20261205/uv20_exact_blocking.md),
not the same-resolution E04 average. The positive Berezin block has
(3/2)(chi-Q lambda/sqrt(3))^T C (chi-Q lambda/sqrt(3)). Therefore the
complete lifted fine matrix is L=D_m+Q^T Q without any rescaling of D_m.
Let c_*>0 be the uniform real accretivity constant for this exact first
lift established by the independent C01 argument. Constants here can
be chosen solely from c_* and the fixed known cell/kernel data.

## Local inverse

Use site graph distance on the actual thermal torus. Antiperiodicity
multiplies seam hops by a sign and does not change norms. Let f be any
real 1-Lipschitz function on this graph and J=e^{a f}. The marked-locality
operator series gives uniformly throughout its polydisc, for site blocks,
||D(z)_{xy}|| <= K e^{-s d(x,y)} with s=-log(1023/1024)/2>0 and a
fixed finite K: truncate at k=max(0,floor((d-1)/2)) and use the tail.
For d=0 use the untruncated uniform bound. A ball of radius r in the
quotient grid lifts to at most (2r+1)^4 sites, so matrix Schur sums for
d e^{-(s/2)d} are bounded uniformly, on both rows and columns.
Consequently ||J D(z) J^{-1}-D(z)|| <= K_1 a for 0<=a<=s/2:
use |e^{a(f(x)-f(y))}-1|<=a d e^{a d}.

Complexify every link inverse holomorphically, also in the transpose
Q^T (it is the real transpose on real fields, not Hermitian conjugation
of complex coordinates). The Q kernels use at most 8 adjoint factors
inside a single cell. On a sufficiently small all-link polydisc Q and
Q^T have bounded norm and positive transport-distance exponent between
3X and x; the directed distance is at most 8. Thus Q^T Q has a bounded
Schur norm and the same O(a) commutator estimate. These bounds remain
valid for D_m for m∈[0,1]. For m>=1 use Re D_m>=1, and for compact
higher mass ranges the same estimate with a mass-range-specific a.
There is no volume or mass-near-zero loss.

For a simultaneous perturbation in arbitrary links, scale the entire
perturbation ray by one complex scalar. Cauchy on the established uniform
operator-norm disc bounds ||L(z)-L(0)|| <= K_2 ||z||_infinity strictly
inside the disc, independently of the number of perturbed links. Shrink
the disc radius so this bound is <= c_*/4, and a so the conjugation
bound is <= c_*/4. The exact real inverse norm is at most 1/c_* by
accretivity, so a two-factor Neumann argument gives
sup_f ||J L(z)^{-1} J^{-1}||<=2/c_* on the smaller uniform disc.
The real adjoint obeys the same estimate by replacing f by -f and
taking adjoints. Cauchy gives all ordered invariant derivatives of
this estimate with fixed-order constants C_r and actual direction
lengths. Repeated and noncommuting link derivatives use separate
ordered exponential variables as in [marked_locality.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a905311353a44b5a1f2ada90d032f6bf88018248/n1/research/overlap_adjoint_20261205/marked_locality.md).

In particular for arbitrary finite site sets X,Y, choose f=d(.,Y)
and use rank <=12 min(|X|,|Y|). The separated operator has
||1_X G 1_Y||_2 <= (2/c_*) sqrt(12 min(|X|,|Y|)) exp(-a d(X,Y)).
The same separated estimate holds for all marked G derivatives with
2/c_* replaced by C_r. Q and Q^T have exact range 8 between root and
site and the stated estimate with fine/coarse site rank; boundaries,
single-cell support and genuine physical factors are unchanged.

## All links in the determinant response

For every nonempty marked list the original-link derivative of Q
is an exact ordered insertion in the original transport product.
It is zero unless a single actual transport path contains every
marked link and is supported in the one cell touched by such a path.
In a path product each variable applies the exact adjoint generator
on the appropriate side, including the signs from reverse traversal.
Repeated variables use the ordered product, not an abelian expansion.
There are 81 path products, coefficient 1/9, each length <=8, per cell.
This yields strictly finite support for all marked Q derivatives and
every nonempty derivative of Q^TQ. A cell block has rank <=972 and
each derivative's operator bound follows from the finite path product.
These facts give true trace-norm (not merely operator-norm) bounds
uniform in volume, including coincident marked lists.

For nonempty marked lists of H the support lies at two sites of one
link and distinct links mixed in the same H factor give zero. Write
R_t=(H-it)^{-1}. Weighted resolvent bound is
||J R_t J^{-1}|| <= 2/(1/2+t^2)^{1/2}, uniformly in real t, with the
same small complex link neighborhood if needed: H is range one and
the simultaneous perturbation plus directional conjugation has norm
<1/(2 sqrt(2)). An r-fold derivative of R_t is a finite ordered sum
R_t H_{I_1} R_t ... H_{I_k} R_t, k>=1, signs explicit by differentiation
of the inverse, where ordered nonempty sublists partition the indices.
Each H_{I_j} has finite rank <=24, is supported at its actual link,
and has volume-independent norm. Choose one factor in trace norm
and others in operator norm. The scalar bound is O_r((1/2+t²)^{-(k+1)/2}),
integrable for every k>=1. Integrating the marked sign-resolvent formula
therefore gives a uniform S_1 bound on all nonempty D derivatives.
If distinct response supports are spatially separated, sandwich the
intermediate R_t by their endpoint indicators; the same weighting
gives e^{-a d} for that gap and the product of such factors along each
ordered term. Taking outer indicators gives the separated
Hilbert-Schmidt estimates above and optional endpoint-to-mark decay.

The same S_1 bound holds for each nonempty derivative of L, including
all genuinely varied Q, Q^T terms. Thus G L_{I_1} G ... L_{I_k} and the
volume-independent trace responses have their required trace ideals;
in terms where marks are separated the intervening weighted G gives
the indicated exponential separation, and adjacent gaps use no decay.
This proves the local response of the scalar first-block Pfaffian,
via 1/2 Tr(G dL) and repeated ordered differentiation, without any
inverse of the physical D_m. It does not perform the C03 subtraction,
prove positivity of the blocked density, or construct the continuum.

Next: plug the independent final C01 constant, run exact checker of
block embedding/Schur constants and trace support including short periods,
then distinct review of C01 and C02 against the unchanged literal clauses.

## Exact constants and replay (03:09 UTC)

C01 independently supplies c_* ≥ 1/360000 across the actual whole admitted first block and every m≥0; the gap uses the physical dimension-reducing Q. The unweighted series gives s≥1/2048 and site-block K≤1024. For a≤1/4096, its weighted Schur slope is bounded by K₁=1024·81·120·4097⁶: shell count ≤(2d+1)^4≤81d⁴; e^(−1/4096)≤4096/4097, and d⁵≤120 binomial(d+4,5). This is deliberately crude but volume independent. A separate exact replay enumerated all 216 internal directed edges per 3^4 cell and their actual tree path transpositions, with maxima (6,4,2,0); 4,000 integer comparisons verified the displayed shell/moment inequalities through distance 2,000. The polynomial factorization and generating function prove the bound for all d, not just the checked range. For Q^TQ a row has scalar absolute transport weights 1/81 through one common root (complex forward/reverse factors stay uniformly bounded), separation ≤8 in the cell, hence a fixed Schur slope. At m≥1 the volume-uniform exponential rate can depend on an upper bound for m. No credit claimed until the independent scope review.

Independent review supplement: weighted trace ideals also hold for ALL marked derivatives. A link-supported H_I stays rank <=24 after conjugation by J, and its bounded range-one kernel implies ||J H_I J^{-1}|| <= e^a times a fixed order-dependent bound. Each (Q^TQ)_I stays rank <=972 and its one-cell bounds likewise survive, with range <=8. Insert J and J^{-1} between every factor in the resolvent derivative formula; at least one H_I has weighted S_1 norm bounded by its rank times its weighted operator norm, while R_t still contributes the integrable (1/2+t²)^{-(k+1)/2}. Consequently each nonempty L_I has uniform weighted S_1 norm. Differentiate the full inverse by ordered inverse-products: each nonempty G_I likewise has uniform weighted S_1 norm. This strengthens the marked separated HS estimate to a rank-free C_r exp(-a d(X,Y)); only the unmarked general separator uses sqrt(min support cardinality). S_1/S_2 here are Schatten norms. For separated marks in any trace product, split it into supported insertions and weighted Green factors, keeping cyclic order and all partitions; one finite-rank factor provides the trace and intervening Green factors provide all declared separation exponents.
