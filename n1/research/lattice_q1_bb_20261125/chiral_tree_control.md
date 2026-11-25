# Chiral tree subtraction and an exact free null probe

This note specializes the [Gaussian Ward replay](free_ward_replay.md)
to the chiral parameter used for the projected curvature. It also
gives a second local regulator for the insertion, leaving the action
and the original Ward variation untouched.

## Exact bare clover artifact

Use complex null vectors v=(1,i,0,0) and w=(0,0,1,i), so
b=F(v,w)=F13+i F14+i F23-F24. Define slash(v)=sum v_mu gamma_mu.
Choose the commuting parameter xi in the common kernel of slash(v)
and slash(w). This is the chiral choice for which the continuum
linearized curvature variation vanishes.

In the canonical weak-field, link-midpoint frame, let k=p+r denote
the sum of fermion and parameter momenta. Both are antiperiodic in
the thermal direction, hence k is periodic. Write c_mu=cos(k_mu/2)
and khat_mu=2 sin(k_mu/2); all momenta are in lattice units. In the
notation of the [original variation](../stage30_20261124/wilson/ward/current_and_ward.md),
the free symbols are

    F_mn = i c_m c_n (khat_m A_n - khat_n A_m),
    Q A_m = c_m psi^T C gamma_m xi.

The first cosine product is the four-clover average; the second
cosine is the two-endpoint link average. Define s_v=sin(k1)+i sin(k2)
and s_w=sin(k3)+i sin(k4). Since slash(v)xi=slash(w)xi=0,

    Q b = i psi^T C [
        s_v (c3^2-c4^2) gamma3 - s_w (c1^2-c2^2) gamma1
    ] xi.

This is the exact free direct insertion, not the whole Ward action.
The Gaussian spectator equation-of-motion contribution cancels
against the separately included spectator variation as in the
preceding replay. On restoring a physical derivative, the displayed
direct cutoff term is O(a^2 |k_phys|^3) at bounded physical external
momenta. This estimate does not suppress hard loop momenta.

For the thermal fixtures use temporal extent 6 and momenta in units
pi/2. Keep p=(1,0,0,1), q=(1,0,0,0) and split endpoints at plus/minus
e2, with F13(-q) and the opposite gluino momentum in the spectator.
The former r=(-1,0,1,-1) gives k=(0,0,1,0) and an exact zero.
The nearby r=(0,0,1,-1) gives k=(1,0,1,0), where the matrix in Qb
including i is i(gamma1-gamma3)/2. With the usual Pauli matrices,
gamma=(X tensor 1,Y tensor 1,Z tensor X,Z tensor Y),
C=gamma1 gamma3, xi=e00, and the spectator spin row e00^T,
the ordered contraction with
D_W(p)^(-1) C^(-1) = (2-i(gamma1+gamma4)) C^(-1)/6
is (1+i)/12. The clover covariance is 1/2 and the endpoint phase
sum is two, so this is also the connected direct coefficient per
color, before common Fourier-volume factors. The Gaussian-integer
numerator 1+i and charge-conjugation identities were independently
checked. This is a tree-level discretization artifact.

## Local curvature with an identically vanishing free chiral response

Let T_rho transport a periodic adjoint field one step to the base
site. Use the compact, gauge-covariant averaging operator

    L_rho = (2 I + T_rho + T_rho^dagger)/4.

For each F_mn let r,s be the two complementary coordinate axes and
replace F_mn by (L_r L_s + L_s L_r) F_mn / 2 before contraction
with v and w. This is a local gauge-covariant change of insertion,
not a change of the Wilson action or of Q. At trivial links each
L_rho multiplies by c_rho^2. In the linear Q variation terms
where Q hits a transport inside L_rho are of higher field degree,
because F has zero constant term. Therefore, each free term
sin(k_m) c_n^2 gamma_n in Q F_mn becomes
sin(k_m) (product over rho != m of c_rho^2) gamma_n.
For fixed m this factor is independent of n, and summing n over
the other null plane leaves slash(w)xi or slash(v)xi. Both
vanish. No division by a cosine was used, so the exact tree null
also holds at Brillouin-zone momenta where some cosines vanish.

The modified curvature retains the same smooth continuum
normalization, with an O(a^2) classical change. It supplies a useful
second discretization in which the free chiral tree artifact is
absent. Its extra links and the full Wilson breaking must still
be varied and kept at order g^2. The two discretizations can
have different bare loop contacts; agreement is a comparison of
matched renormalized products, not an immediate universality
claim. Neither this null nor the free fixture computes Q1(bb).
