# Literal original coordinate-order path multiplicity and periodic geometry

This addresses the finite geometric input of MovingObserver Angle §2
on the actual original physical raw history. It does not create an
auxiliary observer, assume a kinetic or physical mass gap, provide
the complete selected native history, or award a score. The analytic
geometry below is exact. The separate Lean geometry draft is pending
sequential strict replay and is not part of this verified packet.

## 1. Positive edges, ordered endpoints and the unique lift

Use the actual four-dimensional periodic Site and all four
antiperiodic spin transitions of the original raw column. The
physical link at a positive site x on axis a is U_(x,a), and the
negative step from x+e_a to x uses its adjoint transport at the
same positive-link base x. This is precisely the native shift
and inverse orientation in NativeBinding (not a second independent
backward link). The spin phase +/-1 is a scalar in that same
transport. Concatenating original paths preserves all their
actual positive-link bases and orientation labels.

In original MovingObserver History §1, R=L^(N-t) and every
actual query of the step product, including its path replacement
and sorting, is within C_{J,L} R in microscopic units of the
root. These are deterministic enlarged hulls containing all legal
labels and not just a favorable selected sample. When summing
the contribution of one fixed positive edge (w,a), every
endpoint pair whose direct path uses it therefore lies in its
lifted box of radius B=ceil(C'_{J,L} R) about w, with a fixed
larger constant. At fixed d, n=d/a and R<=y^gamma, so
m_box=2B+1<=n eventually. The chosen lifted box is injective on
the physical periodic coordinate space: translate each interval
of m_box consecutive integer coordinates to 0,...,m_box-1;
two equal periodic residues differ by a multiple of n, while
their difference has absolute value at most m_box-1<n.
This applies independently on all four axes. Common lift choice
fixes the positive edge w itself. There is no volume sum over
possible lifts of a physical endpoint pair.

More explicitly, if x is a disjoint fine child of root i and z
is the fine endpoint of an actual path from i in the centered
box substitution, its possible lifts relative to that root are
bounded by the same fixed C R. The direct coordinate-order path
from z to x can be based at w by translating the *entire* lift
by a period vector; this makes its endpoints lie in the above
unique fixed box whenever it uses w. Monotone coordinate segments
remain between their lifted endpoint coordinates. A fixed
positive edge cannot occur twice in one such direct coordinate
path, since each axis is traversed once monotonically in the
common lift, with total axis displacement less than n. This
argument fails for arbitrary long winding path counts; such
paths are not used for the direct path in the bounded hull.
The original non-direct path labels remain fully summed in
their separate probability weights.

## 2. Exact five free coordinates, including a negative traversal

Number the four axes 0,1,2,3 in the fixed coordinate-order
direct path. Let it start at z and finish at x. During its
axis-a segment its coordinate i is x_i if i<a, z_i if i>a,
and runs monotonically from z_a to x_a if i=a. A positive
edge at base w on axis a is consequently traversed, either
forward or backward, exactly when

    min(x_a,z_a) <= w_a < max(x_a,z_a),
    x_i = w_i  (i<a),
    z_i = w_i  (i>a).

For negative traversal the actual step goes from w+e_a down
to w; recording the same positive-link base is essential
for the left-closed/right-open interval above. No positive
edge double-count is introduced by reversing the sign.

The two longitudinal endpoint coordinates x_a,z_a and the
three freely chosen transverse endpoint coordinates
z_i (i<a), x_i (i>a) recover the entire ordered pair (x,z)
once w is fixed. This is an injection into five copies
of the finite box-coordinate set of size m_box. In particular

    #{(x,z): direct path uses (w,a)} <= m_box^5 <= C_{J,L} R^5.

The stronger exact count for an unrestricted common box with
coordinates 0,...,m_box-1 and base coordinate w_a=k is

    2 (k+1)(m_box-k-1) m_box^3,

since endpoints may lie on either side in either order.
The transverse restrictions or actual allowed input sites can
only decrease this. This stronger factor is not needed in
Angle. The pending formal geometry uses an injective key of the
five free coordinates for this R^5 bound and unique periodic lift;
only the analytic argument and exact finite check are asserted here.

For a path contribution rooted at i, x belongs to its unique
disjoint centered digit box. At depth N-t the nested disjoint centered boxes are literally the
single ratio-R centered digit box: in each axis their digits are
d_j-(L-1)/2, and the base-L expansion of the sum has offset
-(L-1)/2 sum_{j=0}^{N-t-1} L^j=-(R-1)/2. The ordinary digits
run through 0,...,R-1 exactly once. The exact actual nativeChild
equivalence in PathMass, applied with n_t and ratio R, identifies
that root as the first coordinate of the unique inverse child record. It remains
unique after projecting the common lift back to the torus.
Thus the multiplicity bound above also counts the triples
(i,x,z) with i determined by x, not another independent
coarse-root sum. One must still sum over all original path
records π at fixed i,z using their true probability weights;
the row/column proof in PathMass and the literal convolution
proof in README yield sum_π w_{i,z,π}<=R^-4.

For any fine vector v, let G(v)^2 be the original sum of
squared covariant differences over positive microscopic edges,
including the four AP signs. Along the direct path,
telescope using the true successive unitary edge transports.
Each path has length <=C_{J,L} R. Cauchy–Schwarz bounds its
squared endpoint difference by this length times the sum of
the squared covariant differences on its traversed positive
edges (a backward oriented difference has identical norm
after multiplying by the unitary forward transport).
Sum with the original endpoint path weights, using exactly
the above edge multiplicity and R^-4 endpoint mass. The
result is <= C_{J,L} R * R^5 * R^-4 G(v)^2
= C_{J,L} R² G(v)^2. This is the deterministic
direct Poincare part of Angle(4), with the correct geometric
power and no missing torus-volume factor. It is not the
physical low-energy estimate of G(v) by itself.

## 3. Exact antiperiodic endpoint phase under path sorting

There is also a direct check of the seam convention. For a
lifted coordinate k in one axis, let q(k)=floor(k/n).
A positive unit step from k to k+1 crosses the actual
antiperiodic seam exactly when k mod n=n-1, equivalently
q(k+1)-q(k)=1. For a negative step from k to k-1, the
canonical positive-link base is k-1 and the same condition
is q(k)-q(k-1)=1. The scalar sign -1 equals its own inverse.
Thus on either oriented step the original seam sign is

    (-1)^( q(k_next)-q(k) ).

For four axes add the integer q's for the changed axis
(each other coordinate is unchanged). The exponent sums
telescopically over the actual lifted path to

    sum_a [ floor(x_a/n)-floor(z_a/n) ].

With prescribed common lifted endpoints this sign is exactly
the same for any sorting of coordinate steps and for exact
cancellation of opposite adjacent steps. Adjacent exchanges
of distinct axes therefore change only the genuine adjoint
plaquette transport, not the spin seam scalar. Winding
different lifts could change the sign and is not silently
identified here. The lift uniqueness and bounds in §1 are
the reason this is valid on the regular observer hull.

The actual corrected relative-frame auxiliary Gram/source
correction does not modify this physical raw S column:
construction MASK and PRIMARY preserve the physical S
and the original normalized raw predictor/noise history
explicitly. Thus these are the exact finite geometric
quantities of the same physical observer B_{t,N}, with its
original wave scalar retained as in Angle. The proof does
not need to compare the frame-corrected auxiliary S to it
as a physical operator. In particular the raw selected
physical law at m=a rho still precedes the normalized
original subsequent noise kernels. Its geometric path
weights and signed transports are independent of the
auxiliary marked representation.

The true hot-face trace expectation, primary rough-overlap
small-ball estimate, physical edge energy comparison,
admitted common fitted primary trajectory and full
native source are further inputs to the whole high-kinetic
observer theorem. The present finite geometry and exact
multiplicity are one actual supplier toward the rubric;
no grade follows independently.
