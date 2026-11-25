# Direct bare one-loop contraction inventory

Use the [improved free-null curvature](chiral_tree_control.md), the
original odd change of variables, and a fixed linear perturbative
gauge with color-diagonal free covariance. This is the perturbation
expansion around trivial links, with gauge zero modes specified or
removed in that expansion. The following reduction is for the
direct endpoint response, not the separate action and spectator
terms of the full Ward identity.

Let X=(Q O)Y, where O is the improved split two-curvature insertion
and Y a separated curvature–gluino spectator. In U=exp(g A)
coordinates write O=sum g^n O_n, Y=sum g^n Y_n, Q on the bosonic
observable as sum g^n D_n, and S=S0+g S1+g² S2+... .
Since D0 O0=0 identically,

    X1=(D0 O1+D1 O0)Y0,
    X2=(D0 O2+D1 O1+D2 O0)Y0+(D0 O1+D1 O0)Y1,
    [<X>]_{g²}=<X2>0 - <X1 S1>0,c.

No S2, S1², Haar or critical-mass action insertion multiplying X0
survives. This does not justify dropping those pieces from another
Ward term whose leading insertion is nonzero. In this chart the
Haar Jacobian has no g-linear term. Generate O_j from each ordered
path, expanding every positive and negative link exponential;
include the complementary transport averages and the split line.
Generate Y1 from all spectator paths. This is a bare expansion;
current and composite counterterms are not thereby determined.

For a link e=(x,mu) define L_x=psi_x^T C gamma_mu xi_x in adjoint
color components, and similarly L_y at y=x+mu, with seam signs
as in the original variation. Then

    g^(-1)(QU)U^(-1)=(L_x+exp(g ad_A)L_y)/2,
    QA=(L_x+L_y)/2 + (g/4)[A,L_y-L_x]
                         +(g²/24)[A,[A,L_x+L_y]]+O(g³).

Multiplying the second expression by
I+(g/2)ad_A+(g²/6)ad_A² gives the first through g². The
coefficients D_j follow by differentiating O at each link A.

## Wick families

* X2 has four gauge letters and two fermions: retain all three
  gauge pairings and the ordered Majorana contraction.
* In X1 S1,g a self-pair at the cubic gauge vertex is zero by
  its antisymmetric color. Retain the six all-cross pairings.
  The single ghost vertex has only an internal ghost pair and
  vanishes by the adjoint color trace.
* For the cubic Majorana term S1,f=psi^T F1(A) psi/2, the
  insertion with the minus sign already included is the linear
  substitution Omega -> -Omega F1(A) Omega in X1. This follows
  by differentiating the ordered covariance F^(-1).
  Pair the one added gauge letter against each of the three
  existing gauge letters. The vacuum Majorana contraction of
  the cubic term vanishes by the color trace.

For an independent subfamily check, in D2 O0 Y0 pair the two
A fields in the double commutator of a single link with each
other. If their adjoint covariance is delta_ab sigma, the
ordered commutator gives

    <[A,[A,L]]> = sigma sum_a [T_a,[T_a,L]]
                = -2 sigma L   (SU(2), T_a=-i sigma_a/2).

Thus that same-link tadpole replaces D2 by -(2 sigma/12) D0
on each link for a common sigma. If the covariance has the same
link-diagonal variance in all directions, the complete subfamily
vanishes by D0 O0=0. For example, a scalar diagonal Feynman-gauge
free propagator with the same omitted zero mode for every gauge
component has that property even on a rectangular thermal box.
With direction-dependent diagonal variances, keep the coefficient
on each link; the cancellation is not automatic. This is only the
pair of gauge fields internal to the double commutator, not the
cross-pairings in D2 O0 Y0 or tadpoles from other operators.

Next: instantiate the finite momentum sums and check against the
full Ward identity, retaining regulator mixing and a separately
fixed composite conversion. This inventory and subfamily null
do not give a one-loop continuum coefficient.
