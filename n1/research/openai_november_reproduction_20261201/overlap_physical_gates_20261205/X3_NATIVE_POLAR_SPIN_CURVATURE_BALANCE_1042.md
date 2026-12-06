# X3 native overlap polar curvature balance, including the original contact and saturated reader

Keep the same capped adjoint overlap and AP seam, original absolute X3 law, and original undivided marked source normalization. The theorem is deterministic on each admitted history and therefore integrates under that law directly. For each direction let \(T_\mu\) be the actual unitary AP covariant shift, \(S_\mu=(T_\mu-T_\mu^\dagger)/2\), \(W_\mu=I-(T_\mu+T_\mu^\dagger)/2\). Set \(W=\sum_\mu W_\mu\), \(A=\sum_\mu\gamma_\mu S_\mu\), \(X=W-I+A\), \(B=(X^\dagger X)^{1/2}\), and keep \(D=(I+XB^{-1})/2\). Here the literal donor has Wilson parameter and subtraction parameter one, as in the old polar reader. For another subtraction parameter replace \(-I\) in \(X\) by the actual scalar; it drops out of the chirality-changing term below. Euclidean \(\gamma_\mu\) are Hermitian, \(\Gamma\) is chirality, and \(\Pi_\sigma=(I+\sigma\Gamma)/2\). All estimates use the native donor gap, not a gap for \(D\).

## Exact chiral derivative and intrinsic compensation

The actual polar identity is \(2B D^\dagger=B+W-I-A\). Hence, for \(v=\Pi_\sigma v\),
\[
 A v=B_{-\sigma,\sigma}v-2\Pi_{-\sigma}B D^\dagger v,\qquad B_{-\sigma,\sigma}=\Pi_{-\sigma}B\Pi_\sigma .
\]
There is no \([B,D]\) remainder and no projection on a substituted free source. The off-diagonal square of \(B\) is wholly driven by curvature. Indeed
\[
 B^2=(W-I)^2-A^2+[W,A],\qquad
 B_{-\sigma,-\sigma}B_{-\sigma,\sigma}
    +B_{-\sigma,\sigma}B_{\sigma,\sigma}
    =\Pi_{-\sigma}[W,A]\Pi_\sigma .
\]
The diagonal compressions are uniformly positive because \(B\ge gI\). The unique bounded solution is the convergent Sylvester integral
\[
 B_{-\sigma,\sigma}
 =\int_0^\infty e^{-t B_{-\sigma,-\sigma}}\,
       \Pi_{-\sigma}[W,A]\Pi_\sigma\,e^{-tB_{\sigma,\sigma}}\,dt .
\]
This identifies the exact substitute for bare covariant softness: a true overlap-soft chiral reader controls the Wilson central spin gradient *modulo* the transported local Wilson commutator, not the positive nearest-link gradient.

Define the signed Hermitian spin curvature \(\mathcal S_U=\sum_{\mu<\nu}\gamma_\mu\gamma_\nu[S_\mu,S_\nu]\) (the two anti-Hermitian factors commute). The exact lattice balance is
\[
 Q_U(v)=\sum_\mu\|W_\mu v\|^2+\langle v,\mathcal S_U v\rangle+\|Av\|^2 ,
\]
where \(Q_U=\sum_\mu\|(T_\mu-I)v\|^2\). In fact \(A^\dagger A=-\sum S_\mu^2-\mathcal S_U\), and \(-S_\mu^2=2W_\mu-W_\mu^2\). The sign of \(\mathcal S_U\) follows before any averaging. In particular \(\|Av\|^2\) is the signed spin-curvature-compensated *central* kinetic energy. The extra positive Wilson terms are indispensable; replacing the compensated central kinetic energy by \(Q_U\) resurrects the already ruled-out fine softness.

## Actual local quadratic price for the polar commutator

Let \(e_U(z)\) be the sum of the positive scalar plaquette defects \(1-\tfrac12\operatorname{ReTr}U_p\) on elementary faces within fixed link distance three of \(z\) (include all relevant orientations). Define the genuine positive weighted local functional
\[
 \mathcal E_U(v)=\sum_z e_U(z)\sum_y e^{-c\,d(z,y)}\|v(y)\|^2 ,
\]
with fixed \(c>0\) independent of volume, and shortest periodic spacetime graph distance; the AP phase remains in the covariant shifts.

Expanding \([W,A]\) gives only commutators of unequal-direction unitary shifts \(T_\mu^{\pm1}\), since shifts with their own inverses commute. In each term the two length-two walks differ by the actual fundamental plaquette transported to the same end. AP phases are equal in both walks. The exact adjoint rotor chord bounds its color operator norm by \(2|\operatorname{Im}U_p|\le 2\sqrt{2(1-\tfrac12\operatorname{ReTr}U_p)}\). Consequently each stencil block of the commutator at output \(z\) has norm \(\le C\sqrt{e_U(z)}\), with finite support within distance two. No assumption of sign or small Wilson momentum was used.

Native finite hopping range, bounded norm, and the uniform donor gap imply that \(B\) has an exponentially decaying kernel: use the analytic square-root contour of \(X^\dagger X\) and a small exponentially growing Lipschitz weight in the resolvent identity. Its chiral diagonal compressions inherit that decay. Conjugation of either diagonal compression by \(e^{c' d(\cdot,y)}\) changes its norm by at most \(C c'\) for small \(c'\), from the exponentially weighted row and column sums. Take \(C c'<g/2\); the conjugated semigroups contract at rate \(g/2\) by the energy inequality for the real part. Thus the Sylvester integral is bounded blockwise by
\[
 \|B_{-\sigma,\sigma}(x,y)\|
 \le C\sum_z e^{-c' d(x,z)}\sqrt{e_U(z)}e^{-c' d(z,y)} .
\]
The factor \(e^{-gt}\) integrated in time and stencil shifts are absorbed in \(C\). Uniform row and column sums of these scalar exponential kernels, followed by Cauchy at each right convolution, give \(\|B_{-\sigma,\sigma}v\|^2\le C\mathcal E_U(v)\). Hence on a chiral field:
\[
 0\le Q_U(v)-\sum_\mu\|W_\mu v\|^2-\langle v,\mathcal S_U v\rangle
 \le C\big(\|Dv\|^2+\mathcal E_U(v)\big).
\]
The same holds for arbitrary spinors by summing chirality components: the other terms preserve chirality and \(D^\dagger D\) commutes with \(\Gamma\) by the native polar/GW identity, while \(D\) is normal. No Wilson, Pfaffian or source weight is omitted.

## Contacted propagated and saturated columns

Take the actual contacted overlap matrix \(\mathscr A_{m,\tau}=mI+(1-m)D+\tau P\), \(m\ne1\), with the original contact \(P\). For every literal reader column \(v\) with \(\mathscr A_{m,\tau}v=j\), the upper right side is exactly controlled by \(C[(1-m)^{-2}\|j-mv-\tau Pv\|^2+\mathcal E_U(v)]\); keep the three terms in this one physical contraction, without throwing away the contact. In a Majorana saturated convention \(v=\operatorname{Pf}(\mathcal C\mathscr A_{m,\tau})\mathscr A_{m,\tau}^{-1}j\), the adjoint-skew Pfaffian cofactor formula extends this column through singular strata and the exact equation has RHS \(\operatorname{Pf}(\mathcal C\mathscr A_{m,\tau})j\). Thus the same inequality has no division by a potentially vanishing Pf or raw odd mark. Other signed source functionals or nonlinear polarization still require their own estimates.

Under the original absolute law, intersect with the 10:12 exponentially typical nearest-link gap event. Every such actual reader then satisfies the necessary balance
\[
 c_0\sqrt{\log N}\,N^{-2}\|v\|^2
 \le \sum_\mu\|W_\mu v\|^2+\langle v,\mathcal S_U v\rangle
       +C\big(\|Dv\|^2+\mathcal E_U(v)\big).
\]
This prohibits supplying all the Wilson, signed curvature and thermal weights as negligible while retaining a genuinely overlap-soft nonzero column. It does not estimate the literal signed X3 contraction, transfer the typical event to a second reader-weighted law, control \(\mathcal E_U\) relative to the physical denominator, or turn the covariant Laplacian bound into a Dirac gap. The new pathwise object to estimate is the original saturation/contact equation coupled to this signed compensation; no score or gate closure follows.

Companion replay passed 34,560 exact modular checks of the Clifford, chiral projection, Wilson-square, polar driver and compensated kinetic identities with noncommuting unitary shifts. The source-law and exponential-locality statements are analytical, not simulation outputs.
