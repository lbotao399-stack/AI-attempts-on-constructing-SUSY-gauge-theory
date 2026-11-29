# Finite bare Wilson measure: coefficient positivity and the negative-mass obstruction

Source convention: the original Wilson operator with unit Wilson parameter and AP spin seam, as in the pinned B08 signed mass-response packet (PR #160, 210765f315e4c5a6595ebdb19ef500723f8e9774). It uses the full fine spin-color space before any Schur or conditioning. The existing flat-holonomy AP obstruction remains valid.

On a finite torus let T_mu be unitary gauge-covariant forward shifts, including the AP seam. The Euclidean Hermitian spin gamma_mu commute with these shifts. In lattice units,
    D_0 = sum_mu [I - (T_mu+T_mu*)/2 + gamma_mu (T_mu-T_mu*)/2].
Changing the sign convention of the anti-Hermitian gamma term does not affect the argument. Hence
    Re <v,D_0 v> = (1/2) sum_mu ||(I-T_mu)v||^2 >= 0.
Every complex eigenvalue of D_0 lies in Re lambda >= 0, including multiplicities. This assertion needs neither normality of D_0 nor a pointwise inverse.

Set P_U(m)=Pf(C(D_0+mI))/Pf(C), fixing a single oriented Berezin normalization at infinite positive bare mass. It is monic of degree q=6V for adjoint SU(2) with four Majorana spin components; its square is det(D_0+mI). The determinant polynomial is real by gamma5-Hermiticity; by uniqueness of the monic polynomial square root, P_U has real coefficients. All roots of P_U lie in Re m<=0, with half the multiplicities of the corresponding determinant roots. Its real factors on the normalized orientation are m+x with x>=0 and (m+x)^2+y^2 with x>=0 and y!=0. Every coefficient of P_U is therefore nonnegative. This includes AP seams and does not require strict positivity at m=0. Integration against any common *nonnegative, mass-independent*, bosonic weight retains coefficient nonnegativity.

Consequences on the positive axis: for every background, m>0 and h>=0,
    P_U(m) >= m^q,
    0 <= (log P_U)'(m) <= q/m,
    1 <= P_U(m+h)/P_U(m) <= ((m+h)/m)^q.
Each linear factor contributes 1/(m+x); a quadratic contributes 2(m+x)/((m+x)^2+y^2). The same finite volume ratio bound holds after positive, mass-independent integration, using pointwise comparison before integration. It is not a volume-uniform estimate.

At negative mass m=-a<0 each quadratic remains strictly positive. Away from the zero sets, sign P_U(-a) equals (-1)^k counting real D_0 eigenvalues in [0,a) with *Pf multiplicity* (half their determinant multiplicity); an exact eigenvalue a gives zero. These are precisely the real-mode sign sectors a negative-endpoint certificate must control. Counting all eigenvalues with real part in the strip would incorrectly include conjugate pairs, which cannot change the real-axis sign. This identifies what must be estimated under the actual signed endpoint law but does not estimate it; the flat AP obstruction precludes substituting AP alone.

Caution: this is the **unmarked** Pfaffian body. Polynomial coefficients of current/probe insertions, the signed two-copy W numerator and D denominator, and mass-dependent tagged/conditioned weights are not covered. No sign bracket, continuum uniformity or B08 score follows.
