# Gaussian Ward replay for the split curvature probe

This is the order-g^0 connected Ward calculation, not the collision
coefficient. Work at the trivial background, with canonical weak-link
coordinates U = exp(g A), curvature b/g, and the free thermal Wilson
gluino. On the gauge side only transverse nonzero-momentum modes are
inverted. Neither compact torons nor integration over a nontrivial
background are part of this perturbative check.

## Quadratic Ward insertion and the complete Wick pairing

Use the variable ordering of [the finite Ward packet](../stage30_20261124/wilson/ward/current_and_ward.md),
especially (15), (17), and (18). Write the free action as
(A^T K A + psi^T F psi)/2, with F = C D_W^(0), and the leading local
odd variation as QA = M psi, Qpsi = N A. Coefficients of the commuting
spinor parameter are included in M and N. The action variation is
A^T (KM + N^T F) psi: in the fermion term the odd product rule and
skewness of F give this sign. Let G = K^+ and Omega = F^(-1), where
the ordered expectation of psi_i psi_j is Omega_ij. The full
free Wilson term and thermal seam are retained in F.

For a clover row v, v G K = v, so for every spin row d,

    v G (KM + N^T F) Omega d^T = v M Omega d^T + v G N^T d^T.

For O = (aA)(bA) and X = (cA)(d psi), put g_uv = u G v^T,
m_v = v M Omega d^T, and n_v = v G N^T d^T. The complete contractions
are:

    <(QO) X>    = g_bc m_a + g_ac m_b
    <O (QX)>    = g_ab m_c + g_bc n_a + g_ac n_b + g_ab n_c
    <(QS0) O X> = g_bc (m_a+n_a) + g_ac (m_b+n_b) + g_ab (m_c+n_c).

In the connected calculation remove precisely the g_ab terms on
both sides. In particular the two connected spectator contributions
g_bc n_a and g_ac n_b are not discarded with the self-contraction.
At order g^0 all parallel transporters are identity; their variations
and the cubic action term start at order g in canonical fields.
They are not declared zero in the loop calculation.

## Transverse thermal fixture

Take temporal extent six, spatial extents divisible by four, and
momentum units pi/2. The gluino mode p=(1,0,0,1) and parameter mode
r=(-1,0,1,-1) both obey the antiperiodic seam. Their sum k=(0,0,1,0)
is a periodic curvature mode. Take q=(1,0,0,0), split endpoints at
plus/minus e2, and use an F13(-q) curvature spectator with a gluino
row d psi(-p). This fixture concerns a component of the full local
odd variation; it is not a matching test of the chiral supercharge
normalization or the continuum equation-of-motion quotient.

The actual linearized clover gives b(k) = -i(A1+i A2). At q,
the same four oriented plaquettes give
<b(q) F13(-q)> = 1/2 per color: the sine equals one and
the transverse free Wilson covariance is 1/(4 sin^2(q1/2)) = 1/2.
No A4 polarization contracts with F13. The link endpoint-average
factor in (15) is one for directions 1 and 2 at k. Thus the varied
curvature is -i times the spin row with gamma1+i gamma2. Choose a
parameter for which this row is nonzero and normalize its
contraction with d to one (the free thermal Wilson covariance at p
is invertible). Both endpoint phases are one. The connected direct
tree contribution is therefore -i per color, or -3i with
-2 tr(T_a T_b)=delta_ab at both insertions, in the stated
Fourier and spin-row normalization. Its existence is a diagnostic:
a nonzero bare signal is not evidence for a loop term.

## Exact independent matrix fixture

Use K = diag(2,3,0), G = diag(1/2,1/3,0), F_12=1, F_21=-1,
Omega = -F, a=(6,0,0), b=(0,6,0), c=(6,6,0), d=(2,-3),
M=((2,-1),(5,3),(7,-4)), and N=((3,1,0),(-2,4,0)).
The nonzero longitudinal component of M drops out. The endpoint,
spectator and action values are respectively 2556, 72 and 2628.
Here g_ab=0, so these are already connected. The exact row identity
holds separately for each of a,b,c.

Next: use the same spin and color conventions in the projected
chiral calculation and specify the current, EOM and normal-product
subtractions before interpreting any order-g^2 signal. For the
companion curvature-gluino channel, a common midpoint isolates the
relative derivative; bare endpoint displacement also includes a
total translation. This note does not claim a lattice loop
coefficient or a continuum construction advance.
