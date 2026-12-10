# B08.5: angular sign audit of the actual overlap response

Dec 10 23:12 UTC. Full native physical link path and mass contrast
on a zero-free chart; no constructed unitary path is taken as a
physical link edit. This complements the 22:42 curvature formula.

The normalized overlap D=(I+V)/2 has V unitary. Put
s(theta)=cos²(theta/2), mu=b²/(1-b²)>0 for the higher physical
mass b, and
    f(theta)=(log s(theta)-log(s(theta)+mu))/4.
Use principal phases theta_i in (-pi,pi), so the physical absolute
Pfaffian log contrast is sum_i f(theta_i) up to a constant. On
each zero-free chart this scalar is exactly right; no claim for
the missing Pfaffian sign or for protected zero sectors.

Let V(t) be the actual overlap unitary induced by a physical link
two-jet. At the anchor put K=-i V' V*, Hermitian, and keep the
true Hermitian acceleration Kdot. At simple spectrum the angular
Hessian is exactly

    F'' = sum_i f'(theta_i) Kdot_ii
        + sum_i f''(theta_i) K_ii²
        + sum_{i<j} [f'(theta_i)-f'(theta_j)]
                     cot((theta_i-theta_j)/2) |K_ij|².

Indeed first-order normal-matrix perturbation gives theta_i'=K_ii.
Using V''=(-K²+i Kdot)V in the second-order eigenvalue formula
gives theta_i''=Kdot_ii+sum_{j!=i}|K_ij|² cot((theta_i-theta_j)/2).
All expressions extend within degeneracies away from theta=pi
by continuity of the trace functional; the equal-angle coefficient
is 2 f'' and one may diagonalize K within a degenerate block.

At zero lower mass,
    f'(theta)=-mu tan(theta/2)/(4(s(theta)+mu)),
and f''<0 throughout (-pi,pi): derivative of tan is positive,
and the derivative of its reciprocal denominator has the same
sign as theta, so their second contribution is nonnegative
before the overall minus. Thus each off-diagonal coefficient
is negative if 0<|theta_i-theta_j|<pi, vanishes at difference
pi, and is positive if pi<|theta_i-theta_j|<2pi. Both signs
occur for the full unitary angular kinetic part. Near the physical
AP zero, eigenvalues can sit on opposite sides of the branch
at principal phases near +pi and -pi; these pairs are in the
positive group despite lying close on the unitary circle. A
statement of uniform angular concavity treating only the same
principal-phase window is therefore false.

An independent 2x2 sign check uses V(t)=exp(i t sigma_x)
diag(exp(i a),exp(i b)): the exact trace/determinant gives
phases (a+b)/2 ± arccos(cos(t) cos((a-b)/2)).
Ten phase pairs spanning both groups with mu=0.3 agree with the
formula by centered difference at 1e-4 (six negative, four
positive, maximum absolute error 2.6e-7). The toy unitary is a
sign/normalization check, not a claim about the native link law.

The physical Kdot term is indispensable and can cancel the
curvature on a gauge orbit. No score or uniform source estimate
is gained. The formula suggests an actual supplier to examine:
control the opposite-branch mixing with the original transported
source, and bound the full physical angular acceleration, rather
than equating a short unitary-circle distance with the sign of a
normalized physical response. Original AP poles and true native
conditional weights cannot be discarded.
