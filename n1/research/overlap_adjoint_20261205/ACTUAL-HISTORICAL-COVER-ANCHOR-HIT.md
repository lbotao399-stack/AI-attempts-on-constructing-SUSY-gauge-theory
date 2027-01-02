# Actual historical cover, anchor and hit norm conversion

The original November donor §7.1 (page 44, lines2296–2306 of
the exact recovered original text) defines d_r(X) as the
minimum number of maximum-norm balls of radius r covering
X whose UNION is connected by nearest-neighbor steps. The
torus geometry is in the actual native lattice units.
Original (119.5), lines51748–65, retains the stored anchor o
in the coefficient weight a_{o,X,J}=Σ_B h^|B|(1+d_o(B))² c_B.
For regular E sum the labels at their actual chosen anchor;
for K sum labels with the hit z in X, still with d_o(B) from
the stored output coefficient anchor, not z. The occupied
Components §1 explicitly retains these weights; incoming E
uses derivatives through six while incoming K only needs
the value norm. Nothing below replaces either literal norm
by a stronger hit-relative norm without a real cost.

The exact actual source ActualHistoricalPhysicalCoverMetricJan02
uses the original native max metric, literal NN adjacency
in the full union of max balls, and minimum number of
center sites via Nat.find. On the finite periodic native
lattice the full lattice of centers is a witness: for any
two sites, perform positive unit runs along the four
coordinates to obtain the desired residues; the full
union is the entire lattice because every ball contains its
own center. Thus every support has a finite cover, including
empty. A listed ball cover is geometry only and does not
add any sampled field location or numerical profile.

## Exact cover diameter

Let K be a minimizing center set of n balls of radius b
covering X with connected union U. For any x,y in X, choose
centers c0,c1 with x in B(c0,b), y in B(c1,b). Make a graph
on the actual finite distinct centers K by joining centers
at periodic max distance ≤2b+1 (distinct vertices only).
For each site v in U choose one actual covering center c(v).
If v,w are nearest-neighbor in U then their periodic max
distance is ≤1, so the triangle inequality and both actual
ball memberships give d(c(v),c(w))≤2b+1. If the centers
coincide there is no edge to traverse. Any genuine NN path
from x to y in U therefore induces a path of centers (after
deleting stationary steps). Changing the choice of covering
center at an endpoint costs at most 2b, and we may simply
choose c(x),c(y) initially as the two endpoint centers.
Erase repeated vertices from that center path: if the same
center appears twice, delete the intervening subpath up to
its second occurrence; the remaining path is connected
because the endpoint center is the same. Finitely repeat
until all center vertices are distinct. This path has at
most n−1 edges, whether or not the lattice wraps. Therefore

    d(x,y) ≤ b + (n−1)(2b+1) + b
           = (2b+1)n−1 ≤ (2b+1)n.

If X is empty there are no x,y to bound. This is an exact
native physical metric argument and does not claim the
same count bounds the length of any *selected* actual
kernel path.

## Prior E anchor-to-hit conversion with a real reserve

At fixed physical hit z, each true E label e with z∈X_e has
its own stored anchor o_e∈X_e, so d(z,o_e)≤(2b+1)n_b(X_e).
For a genuinely paid spare cover exponent δ>0,

    exp[-δ n_b(X_e)] ≤ exp[-δ d(z,o_e)/(2b+1)].

Multiply the measured chosen-anchor term by this weight
and sum first by the actual unique chosen anchor o. Because
every physical label occurs at exactly one anchor, the
result is at most the uniform measured anchor norm times
the finite lattice sum of the displayed weight. The actual
native shell bound follows from the signed box offsets:
for integer d≥0 the number of sites in shell d is no more
than (2d+1)^4 even with wrapping. Summation of this
polynomial against exp[-δ d/(2b+1)] is at most
C_δ(1+b)^5, independent of period. This conservative power
is sufficient for the original delayed polynomial reserve
(no mass gap). The sharper power4 is not needed here.
In particular no inference of a hit norm with the same
cover exponent from the bare anchor norm is justified.

If a current hit-relative basis norm is required in place
of the original stored-anchor one, for every output basis B
the same actual slot metric gives

    1+d_z(B) ≤ (1+d(z,o_e))(1+d_{o_e}(B))
             ≤ (1+(2b+1)n_b(X_e))(1+d_{o_e}(B)).

This also holds for B empty (both farthest distances zero).
Square it for the original slot weight. A second paid fixed
spare exponent ε>0 absorbs (1+(2b+1)n)^2 ≤ C_ε(1+b)^2 e^{ε n}.
Thus E-hit-relative conversion costs at most another fixed
polynomial in b when that second reserve exists. K's original
prescribed hit norm already has the hit test but retains
the stored o; converting its farthest basis weight consumes
only the latter diameter polynomial with the real reserve.
Do not add an E placement sum to K.

These are source-level exact geometry/positive norm
inequalities, with the true native cover definition included.
They establish the missing placement condition of
ActualHistoricalEAnchorToHitJan02, not a proof that the
whole previous fitted derivative/value norm has already
been obtained. Native full source replay still pending.

For completeness, with a=δ/(2b+1)>0 the exact elementary
bound used for the shell sum is

    Σ_{d≥0} (2d+1)^4 exp(-a d)
    ≤ 16 exp(a) ∫_0^∞ (x+1)^4 exp(-a x) dx
    = 16 exp(a) [a^-1+4a^-2+12a^-3+24a^-4+24a^-5].

Indeed, on each interval [d,d+1] the integrand times exp(a)
dominates (d+1)^4 exp(-a d). The displayed integral follows
by expanding the polynomial and four elementary integrations
by parts. Since a≤δ and a^-k=(2b+1)^k δ^-k, this is bounded
by C_δ(1+b)^5 for a fixed δ. No volume factor occurs.
