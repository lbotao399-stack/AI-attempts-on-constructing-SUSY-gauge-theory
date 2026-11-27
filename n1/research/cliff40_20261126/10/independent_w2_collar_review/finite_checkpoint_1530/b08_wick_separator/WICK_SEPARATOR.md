# Exact Wick tensor factors and finite conditional Haar contraction

Native #53 9862aa2a5fe6493ebf35960501100dab6570dc5f,
ward_ensemble/ward_sample.py L23–64 (original AP shifts, projectors and
spin/color order), L67–89 (native source contractions). Use the original
unitary skew C, native_cofactor_bridge charge matrix with per-site Cspin
entries C03=+1,C12=-1,C21=+1,C30=-1 in zero-based spin order, and complete
periodic gauge links. This exact local calculation does not sum remaining
variables or estimate the beta8 Ward signs.

In one global fixed ordering of 12 Grassmann coordinates per site, the
ordered vacuum integrand is the top-degree coefficient of exp(θ^T K θ/2),
K=C D, times Wilson density and /Pf(C) as required by orientation. Split
that exponential over site mass blocks and all oriented positive bonds,
each factor even so they commute. A bond carries both forward and
reverse blocks, each with rank-two spin projection times the adjoint
transport, including original AP sign. Each coefficients table is
indexed by two endpoint masks and the link's quaternion harmonics (or
monomials), with internal site contractions taking the full 12-mode
coefficient. On a disjoint union of ordered masks A,B, the product sign
is (-1)^(# {(a,b): a>b}), and overlapping masks give zero. When a new
site is made internal, use this same exterior sign to move/discharge its
full mask. Do not contract an unsigned determinant tensor or independently
average each use of a repeated link.

For a fixed term of an ordered two-source mark insert its two linear
Grassmann factors in the original order, summing the exact source
weights (clover polynomials on incident links) and its ordered Wick
sign. This is equivalent to the bordered Pf coefficient with the
border sign determined by source ordering. Wilson plaquette, bond, and
source factors meeting a common link all multiply before its conditional
Haar integral. Arbitrary raw P or Q can therefore be eliminated by exact
multivariate tensor contraction with quaternion moments and fermion
exterior masks. A mark term can be contracted separately, so a source
sum does not require connecting all origins in one giant primal factor.

## Actual local conditional contraction

Fix all spectator links to identity, vary the single t=0 positive
temporal link U. Keep exactly four modes in native order
(x spin0 color0, x spin1 color0, y spin2 color0, y spin3 color0).
For gamma0=diag(1,1,-1,-1), forward minus projector sits on y spins
2,3. The two allowed skew entries are K14=-Ad(U)00 and K23=+Ad(U)00,
from -C P_minus, hence the four-mode top Wick coefficient is
-R00². Other connections between these exact four modes are zero.
The six incident Wilson plaquettes all see the same q0, so the original
conditional weight (other factors held fixed) is exp[-48(1-q0)].
This is an actual tensor slice, not a gauge-field sample, a 4D Ward
mark, or an assumption of independence for those six plaquettes.

For t=q0, transverse quaternion direction is uniform S²,
R00=2t²-1+2(1-t²)n0². Since E n0²=1/3,E n0^4=1/5, conditional R00²
equals 7/15−(8/5)t²+(32/15)t⁴. Haar moments E t^(2k) are Catalan_k/4^k;
odd moments vanish. At beta8, contract via the e^48 series numerator
and denominator (common e^-48 normalization); positive bound on
R00²≤1 makes numerator tail ≤ the denominator's tail. After degree
300 the geometric bound on successive ratios gives rigorous enclosure
width <1e-90. Contracted coefficient approximately -0.00202638717,
with exact sign, not a calibrated native Pf or Ward integral.

## Checked cost and limits

Build primal graph with one vertex per positive gauge link and one
per entire site Grassmann mask. Bond hyperedges are (link,x,y) and
plaquette hyperedges contain their four link variables. The checker
enumerates actual N6 periodic adjacency (AP only changes entries) and
a concrete lexicographic path decomposition via the unread neighbor
frontier. Max frontier equals 2063 (1630 links, 433 sites); completed
interior slabs leave 1512 links, 432 sites. This is a checked *upper
bound* on vacuum treewidth for this ordering, NOT a lower bound on
the best ordering, nor a guarantee every frontier assignment is
nonzero. Native mark supports need additional declared local graph
factors, not silently included in these counts.

A dense mask frontier of 433 sites has capacity 2^(12*433)=2^5196
before link harmonics. Even basic gauge labels or high plaquette
truncations make generic dense inference intractable; sparse symmetry,
gauge fixing and exact compression would need separately proved rank
and error control. The one-link contraction demonstrates the algebra
and exact error propagation only. Replay with stdlib Python:
    python3 wick_separator_check.py
