# Exact finite-period Ward endpoint sample law and its cost

Use the complete signed raw Ward rows and their original clocks from
[the regular Pfaffian comparison](../majorana_elimination/regular_reference_ward_moments.md).
Here \(m=-d\), \(d\ge d_0>0\) in the stated cap, \(V=N^4\), and
\(\beta =4\log N\). Constants can depend on \(d_0\). This is a finite
certificate pipeline, not an evaluation of either endpoint.

## Sampling the actual positive reference

The donor log estimate, after \(1-q_p^2\le 2(1-q_p)\), gives
$$
e^{-L E-\epsilon}\le |p_*|/p_m(I)\le e^{L E+\epsilon},
\quad \epsilon=C V e^{-aN}.
$$
Choose \(s=\beta -L>0\) in the sufficiently large \(N\) regime. Propose
a pure Wilson field at stiffness \(s\), and accept with probability
$$
a(U)=|p_*(U)|/p_m(I)e^{-L E(U)-\epsilon}.
$$
The accepted law is exactly the original positive reference
\(\nu _*=e^{-\beta  E}|p_*|,dU/Z_*\), not the absolute physical law
or a gauge-only surrogate. The acceptance probability lies in
$$
[e^{-2\epsilon} Z_g(\beta+L)/Z_g(\beta-L),1].
$$
The donor's bound on the pure mean energy along this stiffness interval
gives a lower bound \(\exp[-C_{d_0}V/\beta -2\epsilon ]\).
Keeping the exact Pfaffian in the accepted row avoids any use of an
absolute physical vacuum division. Conditioning private center signs
at the row stage preserves the means as in the donor.

An exact, if expensive, pure proposal does not need a mixing claim.
Recursively bisect the site box along a longest side into balanced
integer boxes; assign all forward link variables by their tail.
At each node retain the original plaquettes whose four link tails
all lie in that node. All others are absent from that node's action.
Given independent exact child samples, the parent acceptance test
is \(\exp(-s E_{\mathrm{cross}})\), where \(E_{\mathrm{cross}}\) is the sum
of just the retained parent plaquettes missing from both children.
Induction by density multiplication proves the parent law. The
root includes all plaquettes of the original periodic torus, including
the plaquettes crossing the coordinate seam. At a singleton there
are no plaquettes, and independent normalized Haar coordinates
suffice.

At each node the cross terms arise only within one plaquette width of
the cut or across the periodic seam in that direction. Their count
is \(O(b^3)\) when the longest side is \(b\), since the transverse
sides are at most \(b\). Each term is in \([0,2]\), so the mean
acceptance is at least \(e^{-C s b^3}\). Longest-axis bisections
reduce the maximal side by at least a factor comparable to two
after at most four splits, up to endpoint rounding. Hence along
each root-to-leaf path the sum of cube scales is \(O(N^3)\).
Expected Haar leaf draws and local action evaluations to make an
exact pure proposal are bounded by a polynomial in \(V\) times
\(\exp[O(\beta  N^3)]\), as follows by induction from the geometric
attempt bound and by summing leaf costs pathwise. Combining the two
rejection stages gives an expected cost at most a polynomial in
\(V\) times \(\exp[O_{d_0}(V/\beta +\beta  N^3)]\) per exact regular
sample in an ideal exact-arithmetic sampling model. Exact uniform
draws and real acceptance tests are assumed; counting bit complexity
would additionally need certified approximations to the smooth mask
and Pfaffian, with random-threshold refinement. This upper bound
does not show a practical rate at any finite \(N\); the lower bound
on acceptance is not an upper bound on acceptance.

## Connecting this to the simultaneous sign test

With \(D=(P_*,W_*)=Z_*^{-2}(P,\widehat\delta)\), every wedge uses
two independent accepted histories. A finite endpoint can be decided
at confidence \(1-\eta \) by the joint certificate if the appropriate
linear margins dominate the covariance radii. If \(m_{min}>0\) is a
known lower bound on all desired positive linear margins and
\(\max_j|z_j|=M_z\), a deterministic variance upper bound
\(G=C_{d_0}\beta ^{-8} I_2/n\) implies the sufficient scale
\(n\ge c C_{d_0}M_z^2\beta ^{-8}/(\eta  m_{min}^2)\). To pass the
actual random certificate with probability \(1-\eta \), take the
radius smaller than half the true margin. For ratio \(b_N/N\), the
limiting margin even at \(P_*=0\) is at most \(b_N |W_*|/N\).
Thus the true signed floor and exact sampling costs are independent
obligations, not supplied by the absolute moment. At \(N=36\),
\(V=1,679,616\) and \(V/\beta \approx 117,180\); even before multiplying
by the positivity radius, the constructive exponential work upper
bound does not certify a tractable calculation. No signs, margin or
critical trajectory are claimed.
