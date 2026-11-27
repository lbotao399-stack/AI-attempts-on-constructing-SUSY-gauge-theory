# Actual beta8 base-to-zero Wilson/Pf importance weight has infinite second moment

Same original unpinned N6 AP regulator, charge-normalized native #53 Pf
P_m, source pin 9862aa2a5fe6493ebf35960501100dab6570dc5f.
m_b=-1/5184. No native N6 factor or sampling. These data concern a fixed
vacuum-weight transformation, not any particular normalized Ward mark.

Use exact rational normalizer background(geo,1), rotating links (5,2)
and (8,2) around the same two respective axes as FINITE.md, and exact
period-two repetition to N6. At eps=109/2000 and eps=547/10000 the
small N2 complement has gap >.07 uniformly for m in [m_b,0], from
the previously checked 1/8 gap and perturbation norm <=eps, plus |m|.
N6 AP cover preserves all bounds and gives exactly the constant-cell
effective four-block; other sectors stay invertible. Exact Gaussian
rational residual on saved four-RHS columns certifies chiral determinant
scalar f<−1e-7 and f>5e-7, respectively. These are signs of oriented Pf:
at m=0 the whole operator is accretive and invertible, so the Schur
effective block is accretive by triangular lifting, its two chiral
scalars a,d positive, and f=ad+b²>0. Pf(m=0)>0 by continuity to positive
mass. The real normalized Pf and f have the same sign along the
path in m because the oriented complementary factor is nonzero.

Existence of P0>0 throughout the eps segment follows without factoring:
at midpoint .0546, site zero cyclic plaquette words 0 and 4 (ordering
in rooted_loops of base_weight_crossing.py) have both abs(scalar)>1/1000,
and an absolute component of their vector cross product >1/1000. Each
link quaternion along this family has Lipschitz constant <=1/2 (rational
Cayley angle; fixed links are constant). Unit-products are Lipschitz under
sum of link changes, so both plaquette words have norm change <=2|de|,
and the cross product changes by <=4|de|, with |de|<=1e-4. Their
nonparallel axes thus persist, forcing zero covariantly constant mode.
This uses fixed actual native plaquette loops; contractible loops do
not acquire the AP seam sign. On the compact eps segment P0 has a
strict positive minimum. This field segment is embedded because the
rotating-link parameter has a nonzero derivative on this interval.

Use a smooth tubular coordinate chart around that segment (or straighten
one strictly monotone varying coordinate of a selected link). On every
sufficiently nearby transverse slice, endpoint signs of Pb=P_{m_b} are
opposite and P0 stays uniformly positive. Each sliced analytic Pb is
not identically zero and has an interior zero s*. It is uniformly
Lipschitz, hence |Pb(s,y)| <= L |s−s*| near that zero, on the complement
of its isolated zeros. Volume density of product Haar in a smooth
compact chart and Wilson factor exp(-8S) have strictly positive lower
bounds. Tonelli implies integral e^-8S P0²/|Pb| diverges on the tube.
No transversality or unique-root claim is required; a simple transverse
root would be sufficient but is not necessary for inverse moment
divergence. The native base |Pb| measure is positive and finite, and the
first moment of |P0/Pb| finite (exact base zeros are Haar null since the
finite native Pf is analytic and nonzero at the free field). Thus the
raw importance weight has genuine infinite variance. This does not show
that a particular estimator of marks also has infinite variance, because
numerator cancellations can matter. Finite archive weights near one
cannot justify its assumed finite-variance CLT or weight-based ESS.

Replay:
 OPENBLAS_NUM_THREADS=1 python -B -W error base_weight_crossing.py PATH_TO_FROZEN_53 --epsilon .0545 --anchors base_weight_109.npy
 OPENBLAS_NUM_THREADS=1 python -B -W error base_weight_crossing.py PATH_TO_FROZEN_53 --epsilon .0547 --anchors base_weight_547.npy
Both exact residual runs match base_weight_crossing.jsonl. Without supplied
anchors the script regenerates only the two selected tiny CPU factors;
no factors are used in the replay.

See the separate INDEPENDENT_BINARY64_AUDIT.md for applying the theorem
to the actual binary64 mass encoded in the original archived job.
The audit pinned the original markov.py and verifies a complete mass
robustness interval, not a rounding-based guess. This is a different
weight transformation from the existing heavy-mass mark inverse-variance
tests in #53.
