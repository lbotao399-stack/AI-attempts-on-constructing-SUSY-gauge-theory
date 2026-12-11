# Block observability via intrinsic curvature and cell Neumann variance

2026-12-11 08:42 UTC. Research supplement to the exact two-step source block at c656aac290bb0a7caf83c8121099d3efb873358d. This estimate concerns the original transported row, on a specified curvature subdomain only.

Let \(s=9\) and \(P=Q_{12}^{\dagger}Q_{12}\). For each cell write \(v_x=R_xu_x\), where \(R_x\) is the actual product-row parallel transport from the site to the root, and write \(q=\lVert Q_{12}u\rVert\). The row uses a single unitary matrix per site and coefficient \(s^{-2}\). Consequently
\[
 \|u\|^2-q^2=\sum_{\rm cells}\sum_{x}\|v_x-\overline v_{\rm cell}\|^2 .
\]
This does not assume that the chosen transports align any links.

For an internal nearest-neighbor edge \(e=(x,y)\), let the loop comparing \(R_y\) to \(R_x U_{xy}\) admit a filling with at most \(A_*\) elementary plaquettes in the cell. Keep \(A_*\) as the maximum needed by the actual path catalog; it is finite at fixed block size if paths stay in the cell. The unitary telescoping estimate gives \(\|R_y-R_xU_{xy}\|\le A_*\epsilon\) for \(\epsilon=\sup_p\|U_p-I\|\), in the representation acting on \(u\). In the direct sum over positive internal edges, the comparison error is at most \(2A_*\epsilon\|u\|\), because a site is the head of at most four such edges.

The exact cubic-cell Neumann gap for the unweighted sum of squared edge differences is \(\lambda_s=2(1-\cos(\pi/s))\). It follows by tensoring the path-graph cosine basis with the gauge-free fiber. Therefore for the real covariant Wilson kinetic form \(W=\frac12\sum_\mu\nabla_\mu^\dagger\nabla_\mu\),
\[
 \sqrt{\lambda_s}\sqrt{\|u\|^2-q^2}
 \ \le\ \sqrt{2\langle u,Wu\rangle}+2A_*\epsilon\|u\|.
\]
Only internal edges enter on the left. Global holonomies, antiperiodicity, and disconnected roots do not require a global gauge choice.

For normalized overlap \(D=(I+V)/2\), \(V\) the polar unitary of \(X=W-I+\not\nabla\), write \(p=\sigma_{\min}(X)\), \(M=\|X\|\). The exact polar identity \(X^\dagger=|X|(2D^\dagger-I)\) and normality of \(D\) give
\[
 \langle u,Wu\rangle \le (1-p)\|u\|^2+2M\|u\|\|Du\|.
\]
For \(\|u\|=1\), split \(q\ge1/2\) from \(q<1/2\). In the latter case let \(b=(\sqrt{3\lambda_s/4}-2A_*\epsilon)_+\); then
\(\|Du\|\ge[(b^2/2)-(1-p)]_+/(2M)\). In particular the product-row observability constant is at least
\[
 \min\!\left\{\tfrac14,\left(\frac{[\,b^2/2-(1-p)\,]_+}{2M}\right)^2\right\}.
\]
The criterion uses only native curvature and Wilson-kernel singular bounds and does not compare to an independent gauge history. It is useful only when the right-hand side is strictly positive.

## Sharper exact flat check

For a flat gauge connection, choose the cell frames above and Fourier-diagonalize the commuting covariant shifts globally, keeping any holonomy and antiperiodic shift. For each spin-color mode let \(w_\mu=1-\cos k_\mu\), \(w=\sum_\mu w_\mu\). Then
\[
 |X|^2=1+2\sum_{\mu<\nu}w_\mu w_\nu,\qquad
 |D|^2=\tfrac12(1+(w-1)/|X|).
\]
Since \(1\le|X|\le7\) and \(0\le w\le8\), for \(w\le1\) the second expression is at least \(w/2\), and for \(w\ge1\) it is at least \((w+6)/14\ge w/8\). Hence \(\|Du\|^2\ge\langle u,Wu\rangle/8\). The exact cell formula at \(\epsilon=0\) yields \(\|Du\|^2+q^2\ge(\lambda_s/16)\|u\|^2\). In particular at \(s=9\), \(\lambda_s/16=(1-\cos(\pi/9))/8\); it is uniform in volume and torus holonomy. Both arguments extend to fixed deeper blocks using the actual row paths and cell size, but the displayed constants need not remain uniform in depth.

No estimate over the full original coarse integrated law, no second block admission for the original full collar, and no C16 completion follow. The gap needed next is either a proof that the actual residual can be charged outside this sufficient domain, or a stronger native kinetic comparison valid over the original admitted law.
