# First native temporal-link loop with a shared spatial boundary

Pin source #53 9862aa2a5fe6493ebf35960501100dab6570dc5f;
ward_ensemble/ward_sample.py original nonwrap temporal hop and native
orientation. On periodic N6 vary four parallel time-zero temporal links
on a spatial 2-by-2 square ordered 0,1,2,3 around the square. All other
links are fixed I except optionally the original spatial 01 boundary
link at time zero is fixed to -I. The corresponding t=1 spatial boundary
remains I. Exact adjacency enumeration gives 4 solo plaquettes per
temporal link, and one shared plaquette on each of the four cycle edges;
the changed spatial boundary flips exactly shared edge 01. Fixed-only
plaquette constants can be separately included if comparing full Gibbs
weights across spectator configurations; the following comparisons
concern the 20 affected plaquettes.

With spectators so chosen the original local weight is
 exp[-160+32 Σ_i q_i0+8 Σ_(ij) s_ij q_i·q_j].
The cycle's signed product is +1 or -1. Changing quaternion variable
signs at vertices changes signs on two incident edges, leaving signed
product invariant; hence a tree-style sign transport cannot remove the
frustration. One cannot ignore changes in external linear tilts even
on a tree; they are kept exactly here.

Eliminate the two checkerboard vertices using radial Z of STAR_ELIMINATION.
With two retained leaves r,s each eliminated factor has
 h=32e0+8(s1 r+s2 s) and depends on invariant
 u=|h|²/4=288+128(s1 r0+s2 s0)+32s1*s2(r·s).
The remaining external field is e^(32(r0+s0)). The separation is
three scalar invariants (r0,s0,r·s); conditional on r0,s0, write
r·s=r0*s0+sqrt(1-r0²)sqrt(1-s0²)w with w uniform [-1,1] from directions
in S². This is a compressed interacting separator, not a product of
one-link marginals. For the fixed retained quaternions listed in the
checker, one affected Z factor differs by a strict ratio ~7706.953.

The first closed-cycle Taylor monomial has exact Haar moment
 E(Π_cycle q_i·q_j)=(1/4)^3=1/64: iteratively contract two incident
vectors using E qq^T=I/4. With the two opposite native -R00 temporal
bond entries selected, the loop moment becomes (1/4)^2*(1/36)=1/576.
The last 1/36 is the two-link weighted quadratic moment from
TWO_LINK_SEPARATOR. Both coefficients flip sign with the boundary twist.
This marked coefficient is not a sign statement for the full interacting
marked polynomial.

At actual beta8 all coefficients of the unmarked local Wilson integral's
shared/linear Taylor expansion are nonnegative before putting edge signs:
multinomial weights are positive and odd moments vanish. Changing one
edge from positive to negative subtracts twice every odd-power term
without cancellation. Selecting first power on all four cycle edges
and zero external linear order yields exact strict gap at least
 2 * e^-160 * 8^4 /64=128e^-160>128*10^-80.
It is a lower bound for the local partition comparison, not a claim
about fixed-only plaquette constants elsewhere. Truncate all four shared
exponentials at degree 200. By telescoping, each omitted term is bounded
with other shared factors <=e^8 and external factors <=e^128. Thus the
absolute physical-unit residual across all edges is <=4e^-8
(8^201/201!)/(1−8/202)<10^-190. This applies also when multiplying a
bounded selected coefficient with modulus <=1. No full lattice, no
Ward sign or sample.

Replay: python3 loop_separator.py. Adjacency, original selected
edge change, full-Haar coefficients and finite-precision exact bounds
are checked, so mismatched spectator incidence fails.
