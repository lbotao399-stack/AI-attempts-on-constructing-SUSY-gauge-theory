# Positive-width projected solve with off-space residual certification

Take the original normalized overlap operator \(D\), so \(\operatorname{Re}D=D^\dagger D\), and the actual orthogonal source-complete projection \(Q\). Let \(M=D+aQ\) at an allowed positive width \(a\), on the invertible reference locus. The original raw zero-width Pfaffian coefficient is recovered by the exact finite matrix in B085_ONE_POSITIVE_REFERENCE_BORDERED_SOURCE.md; only its projected inverse block uses a fine solve.

For an approximate solution \(\tilde x\) to \(Mx=u\), let \(r=u-M\tilde x\). Certify a split \(r=q+D^\dagger y,\ Qq=q\) by the original matrix action, with \(p\ge\|q\|,\ Y\ge\|y\|\). For \(e=x-\tilde x\), write \(X=\|Qe\|\), \(Z=\|De\|\). The actual error lies in the ellipse
\[
 (Z-Y/2)^2+a(X-p/(2a))^2 \le Y^2/4+p^2/(4a),
\]
since \(Z^2+aX^2=\operatorname{Re}\langle e,r\rangle\le pX+YZ\). In particular
\[
 X\le \frac{p+\sqrt{p^2+aY^2}}{2a}.
\]
A pure \(D^\dagger\)-range residual now costs \(Y/(2\sqrt a)\), rather than requiring a uniform full-volume inverse bound on \(M\). A pure projected residual costs \(p/a\). On the actual finite lattice the proposed split must be verified; for a chosen \(q\) it exists exactly when \(r-q\perp\ker D\). This admits singular \(D\) with invertible \(M\). Finding a useful witness is separate, especially at tiny singular values; an unverified approximate \(D^\dagger\) witness is not sufficient. Split optimization can use any certified pair, and a raw residual with an enclosed unresolved remainder needs an additional independent estimate.

A second independent constraint on the complete port is exact. Put \(T=QM^{-1}Q|_Q\), \(F=DM^{-1}Q|_Q\), and let \(I_Q\) be the identity on \(Q\). Applying the same identity to all projected right-hand sides and polarizing gives
\[
 \operatorname{Re}T=aT^\dagger T+F^\dagger F,\qquad
 I_Q-(I_Q-2aT)^\dagger(I_Q-2aT)=4aF^\dagger F.
\]
Consequently the port must lie in a matrix contraction disk. This and the ellipse are separate projected validation constraints, with no full-gap assumption. The finite Pfaffian reconstruction uses the charge-paired congruence of this port; the same column error norms apply because the adapted basis is unitary. Bound the ordered Pfaffian/cofactor polynomial on verified finite skew entry intervals and preserve its reference Pfaffian and all ordered contacts. This does not certify the sign of an ambient gauge mean, exact division at a zero reference, or an unprojected source.

Exact rational replay in check_B085_projected_residual_and_port.mjs: 1,056 checks on 176 invertible reference instances, including 41 singular unshifted D, 169 residuals not contained in the port, and seven zero D-adjoint witnesses. Orthogonal rational rotations generate D=(I+R)/2, including conjugated clean kernel examples; these are algebra checks, not simulations of the interacting AP ensemble. Independent analytic audit confirms the ellipse and ordered Pfaffian scope. The port identity additionally follows by polarization and is directly replayed.
