# Actual beta8 marked four-link cavity: rigorous invariant boxes

Use precisely the two spatial spectator boundaries and original #53
Wick entries in LOOP_SEPARATOR.md. Retain opposite temporal links r,s
and mark their product of two native -R00 bond coefficients, i.e.
R00(r) R00(s). Eliminate the two other temporal links by full SU(2) Haar,
not by coordinatewise marginals. This is a local Wick tensor contraction,
not the measurable Ward numerator or a full-lattice Pfaffian.

Put t=r0,u=s0 and w=dot of their unit transverse three-vector directions;
for independent Haar, w is uniform on [-1,1] conditional on t,u. Then
d=r·s=tu+sqrt(1−t²)sqrt(1−u²)w. The two radial arguments are both
x=288+128(t+u)+32d for the all-positive boundary; for the frustrated
boundary one radial argument is y=288+128(-t+u)-32d instead.
Remaining weight = exp[-160+32(t+u)]Z(x)Z(x or y).
No AP temporal wrap occurs for the observed bonds.

With R00(r)=2t²−1+2(1−t²)n_0², integrate simultaneous transverse rotations:
E n_0²=1/3 and E n_0² n'_0² |w=(1+2w²)/15. Consequently the exact
mark multiplier conditional on (t,u,w) is
 (4t²−1)(4u²−1)/9 + 4(1−t²)(1−u²)(6w²−2)/45.
Keep this possibly signed expression in interval multiplication, not
as a positivity assumption. The remaining density relative dt du dw
is (2/pi²)sqrt(1−t²)sqrt(1−u²).

The stdlib verifier partitions each scalar into 64 exact dyadic
subintervals. Every square, product and sqrt interval has outward
integer rounding at common 2^-20 scale. All operations and whole-cell
weights enclose endpoints and interiors. Positive monotone radial Z and
the translated positive exponential are bounded by integer-argument table
entries (inward rounding never used); rational Taylor sums and
geometric series remainder provide the tables. Radial inputs satisfy
0<=x,y<=576 and the shifted exp input belongs [0,128], by triangle
bounds so intersecting with table caps is safe. The common exp(-224)
factor is enclosed by reciprocal rational exp Taylor; Machin identity
with alternating arctan bounds encloses pi. Each cube multiplies
its marked and unmarked interval by exact dyadic volume. A signed mark
interval touching zero or boundary ratio <=5000 fails assertions.

Replay: python3 loop_marked_integral.py 64
All exact lower endpoints are positive. The marked unnormalized integrals
are independently bounded (approximately, printed diagnostics):
 no frustration [6.64046e-13,3.05259e-10];
 frustrated [3.52731e-19,1.22815e-16].
Exact lower/upper arithmetic proves a strict ratio >5000 in the
unnormalized marked cavity integrals. No conclusion about the ratio of
normalized marked averages, the sign of a complete Pf sum, fixed-only
plaquette constants outside the cavity, or any Ward expectation.
