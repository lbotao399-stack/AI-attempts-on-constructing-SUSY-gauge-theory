# Shift-free native overlap spectral comparison from localized Wilson curvature

2026-12-11 10:12 UTC. Same-history deterministic comparison for the adjoint AP overlap. No conclusion on the exceptional soft void probability or complete-only credit.

Let \(W=\frac12\sum\nabla_\mu^\dagger\nabla_\mu\), \(C=\not\nabla=-C^\dagger\), \(X=W-I+C\), \(A=X^\dagger X\), \(P=A^{1/2}\), \(D=(I+XP^{-1})/2\). Fix the actual strict curvature domain on which the localized Wilson comparison gives
\[
 A\ge \delta I,\qquad A\ge I-E,\qquad E=\operatorname{diag}(e_x)\ge0,\quad
 \sum_x e_x^2\le C_\delta\sum_p\|I-U_p\|^2 .
\]
Here \(e_x\) is the positive finite-stencil sum of local plaquette norm defects obtained from the same-history commutator expansion. For example the conservative uniform constant 42 gives such a domain when \(42\sup_p\|I-U_p\|\le 1-\delta\), in the representation used in \(X\). An independently validated uniform gap on a broader admissible collar also suffices here; we do not need an upper bound below one on the defect weight. We write \(\omega_x\) for a comparable finite-stencil defect dominating the blocks of \([W,C]\), with the same squared-sum control.

### Local congruence

An exact algebraic identity is
\[
 P^{1/2}D^\dagger D P^{1/2}
 =\tfrac12(W+P-I)+\tfrac14(B+B^\dagger),\qquad
 B=[P^{1/2},X]P^{-1/2}.
\]
Indeed \(D^\dagger D=\operatorname{Re}D\), and \(X+X^\dagger=2(W-I)\). To bound the first term without assuming \(E<I\), note \(A+E\ge I\) and use
\[
 I-P\le (A+E)^{1/2}-A^{1/2}
 \le \pi^{-1}\int_0^\infty t^{1/2}(A+t)^{-1}E(A+t)^{-1}\,dt .
\]
The latter inequality follows by writing the resolvent difference as a congruence of \(B_0(I+B_0)^{-1}\le B_0\), \(B_0=(A+t)^{-1/2}E(A+t)^{-1/2}\). The same local exponential resolvent estimate below bounds it by a diagonal exponentially smoothed defect. The commutator has no uniform-curvature shift: \([A,X]=[X^\dagger,X]X=2[W,C]X\), a fixed-stencil matrix of actual local defects. Use the exact fractional-power commutator
\[
 [A^{1/4},X]=\frac{\sin(\pi/4)}{\pi}
            \int_0^\infty t^{1/4}(A+t)^{-1}[A,X](A+t)^{-1}dt .
\]
A gapped finite-range resolvent has kernel bounded by \(C(\delta+t)^{-1}e^{-c\,d(x,y)}\) with the same \(c>0\) for all \(t\ge0\). To see this, conjugate by an exponential of the distance from a test site: the bounded finite-hop perturbation has norm \(O(c)\), choose it below \(\delta/2\), then use the resolvent identity and invert the conjugation. The same bound integrated against the negative fractional-power density yields an exponential kernel for \(P^{-1/2}=A^{-1/4}\). These are bounds on the finite torus with true AP shifts; they use the Hermitian gap and make no global gauge choice.

If a local stencil of coefficients bounded by \(\omega_x\) is sandwiched between such exponentially local operators, the absolute quadratic form is bounded by a constant times \(\sum_y (e^{-c' d}*\omega)_y\|u_y\|^2\): use Cauchy–Schwarz on each exponential row followed by the bounded path multiplicity. Integrating \(t^{1/4}(\delta+t)^{-2}\) is finite. Thus for a nonnegative smoothed defect \(V_\omega\),
\[
 P^{1/2}D^\dagger D P^{1/2}\ \ge\ \tfrac12 W-V_\omega,\qquad
 \sum_y V_\omega(y)^2\le C\sum_p\|I-U_p\|^2 .
\]
The constants depend on the strict gap and finite stencil. The last inequality is discrete Young convolution using the summable exponential, not a supremum replacement.

### Finite-rank price, then an unshifted hard spectrum

A finite-volume estimate gives
\[
 r:=N_-\bigl(\tfrac14W-V_\omega\bigr)
   \le C(1+\textstyle\sum_y V_\omega(y)^2).
\]
For completeness take \(T=\tfrac14W+N^{-2}\) and \(v=V_\omega+N^{-2}\). The Birman–Schwinger map is \(u\mapsto e^{-tT/2}v^{1/2}u\) into the direct integral over \(t>0\). Split at each column \(t v_y=1/4\). The part with \(t v_y\le1/4\) has operator norm at most \(1/2\), by heat contraction and integrating \(v_y\,dt\). The other part has Hilbert–Schmidt norm squared bounded by
\[
 \sum_y C v_y\int_{1/(4v_y)}^\infty t^{-2}dt \le C \sum_y v_y^2 .
\]
Here the true unshifted covariant heat diagonal is dominated by the periodic scalar heat diagonal by the walk expansion; the shift \(N^{-2}\) in \(T\) gives the displayed \(Ct^{-2}\) at all times. This shift cancels between \(T\) and \(v\) in the negative-index comparison, and \(\sum_y N^{-4}=1\) on the \(N^4\) torus. Singular values of the full map above one are bounded in count by four times the squared Hilbert–Schmidt norm of the large-time part. This proves the finite-rank price without adding a uniform negative shift to the final spectrum.

On the positive spectral subspace of \(\tfrac14W-V_\omega\), the congruence form is at least \(W/4\). Min–max, deleting only that rank \(r\) and using \(\|P\|\le M\) for the congruence, implies
\(\lambda_{j+r}(D^\dagger D)\ge (4M)^{-1}\lambda_j(W)\).
After rounding \(r\) upward to physical quartet multiplicity, the conditional ordinary hard-tag mean at squared mass \(a=N^{-4}\) is therefore bounded uniformly: the unshifted covariant Laplacian comparison pays it via \(\operatorname{Tr}e^{-tW}\le C[N^4(1+t)^{-2}+1]\). In particular there is no artificial \(N^4\eta^2\) loss from replacing the local defects by one uniform \(\eta\).

This controls the deterministic hard complement wherever the explicit localized Wilson gap input holds. It does not bound the remaining \(\lceil r/4\rceil\) lowest quartets or determine the massless Pfaffian weight. Nor does it provide an integrated C16 source remainder or full second-block reentry. The key statistical problem is the actual low spectral occupation conditional on where the curvature energy sits, not the hard tail.
