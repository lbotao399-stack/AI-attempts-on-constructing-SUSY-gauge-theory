# Noncommuting curvature-safe orientation at cutoff-independent negative mass scales

Use four unitary adjoint covariant shifts T_mu with the original antiperiodic temporal seam from #53. Define epsilon=max_{mu<nu} ||[T_mu,T_nu]||. By unitarity this is the maximum adjoint plaquette defect. The same bound holds if either shift is inverted. Set W_mu=I−(T_mu+T_mu*)/2, F_mu=I−T_mu, B_mu=(T_mu−T_mu*)/2, W=sum W_mu, K=sum gamma_mu B_mu. The gamma matrices are Hermitian and satisfy Clifford anticommutation. D_W(m)=m+W+K, W_mu≥0 and B_mu*B_mu=2W_mu−W_mu².

The anticommutator W_mu W_nu+W_nu W_mu differs from F_mu* W_nu F_mu≥0 by 1/2 times F_mu*[F_mu,W_nu] plus its adjoint. Its Hermitian lower bound is therefore −2 epsilon. Each Clifford cross term in −K² has norm ≤epsilon, and each of the 12 distinct-axis Wilson–Clifford commutators in [W,K] has norm ≤epsilon. Thus the exact quadratic form bound is

    D_W(m)*D_W(m) >= m² + 2(m+1)W − 30 epsilon.

It includes the exact commuting Fourier m²+positive-cross bound at epsilon=0, but a direct lower bound at small negative mass only tolerates epsilon=O(m²). To get a wider domain, first anchor at m=−1, giving sigma_min D_W(−1) >= sqrt(1−30 epsilon). Then D_W(m)=D_W(−1)+(1+m)I and the reverse triangle inequality give

    sigma_min D_W(m) >= sqrt(1−30 epsilon) − (1+m) > 0
    if −1<m<0 and epsilon < (−2m−m²)/30.

This is a singular-value bound on the actual finite-lattice noncommuting Dirac operator, independent of side length and spin-seam gauge choice. On m_N=−b/beta_N with fixed b>0 and beta_N→∞ the sufficient plaquette condition is order beta_N^(-1), not N^(-2). It does not imply orientation from a mass homotopy to zero for arbitrary fields in this cap.

A global noncommuting orientation section: choose a flat reference V, with temporal adjoint holonomies not equal to the AP-cancelling angle pi. For oriented link logs A_e in so(3), put U_e(s)=V_e exp(s A_e). If max_e||A_e||=a, telescoping each oriented product against its flat counterpart bounds every adjoint plaquette defect by 4a along the whole segment. Take a< (−2m−m²)/120 at the fixed mass. The cap inequality excludes zeros all the way to V without changing m. Flat V has W>0 due to noncancelled AP phase; with epsilon=0 the quadratic form bound is strict all along m≥−1. Hence its charge-normalized Pfaffian is positive by the large-positive-mass convention. Sign + persists along the link section even with noncommuting perturbations. Example: at m_N=−b/beta_N, a_N=b/(120 beta_N) satisfies the strict bound when b/beta_N<1.

Limitations: pointwise curvature at just the target does not furnish the oriented deformation; disconnected admissible sectors are not excluded. No proof that this uniform small-link section has substantial equilibrium measure. In particular ordinary local curvature fluctuations of order beta^(-1/2) cannot simply be compared to the stricter beta^(-1) worst-plaquette cap. Average Wilson action or thermal holonomy alone also does not imply this cap at arbitrary spatial link values. This provides a sufficient noncommuting section, not the physically weighted Ward denominator, nor the B08 interacting root.
