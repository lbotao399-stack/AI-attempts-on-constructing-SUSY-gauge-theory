# Actual local fixed-exterior Pf repair with source weights

This is a conditional comparison on a fixed original gauge exterior, not a global cap measure. It uses the true half overlap with AP, the original positive vacuum (or the retained positive width pivot), and original Gaussian/Majorana source coefficients. The reference must itself satisfy a specified positive normalization and Wilson sign gap. **Candidates may have arbitrarily small Wilson eigenvalues.** No signed Ward normalization is inferred.

## Finite-rank Wilson spectral crossing removal

Fix an exterior and let the candidate and reference differ only on \(k\) fermion-active gauge links. Write their finite-range Hermitian Wilson kernels as \(H,H_0\), and suppose \(H_0\) has gap \(g>0\). Then \(H-H_0=\sum_{e=1}^k E_e^\dagger L_e E_e\) where \(E_e\) selects a fixed number of endpoint degrees and \(L_e\) is uniformly bounded, hence rank at most \(Ck\). Spectral min-max for finite-rank Hermitian perturbations implies at most \(C'k\) eigenvalues of \(H\) in \((-g/2,g/2)\): each end counting function can change by at most \(\operatorname{rank}(H-H_0)\). Move only these eigenvalues to \(\pm g/2\), preserving each sign; this yields \(\widehat H\) with gap \(g/2\), \(\operatorname{sgn}\widehat H=\operatorname{sgn}H\) exactly on the original defining domain, and \(\|\widehat H-H_0\|_1\le C_g k\). This move is an algebraic device to evaluate the exact original overlap; it is not a physical mass change or a regulator swap. A contour along the two uniformly separated real spectral intervals and the resolvent identity then give
\[
 \|D(U)-D(U_0)\|_1\le C_g k.
\]
The same holds for the positive pivot \(A=D+\alpha P\): the rooted projections can differ only in blocks with modified paths, and their difference has rank at most \(Ck\) and norm bounded uniformly. Compare to a reference with A-gap \(\sigma_0>0\) to obtain
\[
 \|A(U_0)^{-1}[A(U)-A(U_0)]\|_1\le C_g k/\sigma_0.
\]
There is no hypothesis on a pivot gap of the candidate.

## Stronger physical comparison at a flat reference, no artificial mass gap

For the original physical \(A=D\), let \(U_0\) be flat trivial (all links in a gauge). Though the free AP singular gap tends to zero, for each coordinate endpoint injection \(E_e^\dagger\) there is the uniform free Fourier bound
\[
 \|D_f^{-1}(z-H_f)^{-1}H_f^{-n-1}E_e^\dagger\|_1
 \le C_g g^{-n-1},
\]
on the fixed sign contours. Indeed all spin factors except \(D_f^{-1}\) have the indicated bounded momentum norms, and each coordinate column of \(D_f^{-1}\) has squared norm bounded by \(V^{-1}\sum_p C|p|^{-2}\le C'\) on the AP mesh in dimension four. There are a fixed number of endpoint columns. Without the \(H_f^{-n-1}\) factor the same estimate holds with right side \(C_g\).

Let \(\Psi\) be an orthonormal column matrix of the actual low Wilson modes used above, \(H\Psi=\Psi\Lambda\), \(\|\Lambda\|\le g/2\). Expand exactly
\[
 \Psi=-\sum_{n=0}^\infty H_f^{-n-1}(H-H_f)\Psi\Lambda^n.
\]
This converges by the strict \(1/2\) norm contraction. The local rank representation of \(H-H_f\) and the endpoint bound give
\[
 \|D_f^{-1}(z-H_f)^{-1}\Psi\|_1\le C_g k\sum_{n\ge0}2^{-n}
 \le C_g' k.
\]
In the contour resolvent difference between \(\widehat H\) and \(H_f\), put the reference resolvent on the left of the perturbation. The original local perturbation costs at most \(C_g k\) in this reference-weighted trace norm. Its sign-preserving low-mode correction \(\Psi T\Psi^\dagger\) costs the same by the preceding expansion and \(\|T\|\le C_g\). The right \(\widehat H\) resolvent is uniformly bounded. To handle the onsite Clifford factor in \(D=(1+\gamma\,\operatorname{sgn}H)/2\), place \(\gamma\) next to \(D_f^{-1}\); the same endpoint/momentum bound holds unchanged. Therefore
\[
 \|D_f^{-1}(D(U)-D_f)\|_1\le C_g k
\]
for **arbitrary** candidate variations of the \(k\) links, off the Wilson sign singular set of the original definition. More generally, a reference need not be flat if the displayed reference endpoint-column estimates, with \(D_0^{-1}\gamma\) on the left and the Weyl-safe \(g^{-n-1}\) loss, are certified. This is a local massless propagator hypothesis, not a global AP spectral gap assumption.

## True local conditional deficit bound, with original finite fermion spectators

Write \(M\) for the actual candidate Dirac matrix (either \(D\) or \(A\)), \(M_0\) for a reference with \(p_0=\mathrm{Pf}(CM_0)>0\), and \(\mathcal C_0\) for the comparison cost per varied link: \(C_g/\sigma_0\) in the initial case, a volume-independent \(C_g\) in the flat physical case above. The determinant identity gives
\[
 p(U)\le p_0\exp(\tfrac12\|M_0^{-1}(M-M_0)\|_1)
 \le p_0 e^{C\mathcal C_0 k}.
\]
This is genuinely normalized to the same fixed exterior, so there is no extensive background factor. For particular actual finite spectator insertions with bounded coefficient norms and coordinates contained in a fixed compatible finite projector \(J\), keep each literal contact and apply the earlier raw bordered cofactor inequality. Up to their explicit source norm product, a term of fermion degree \(2r\) is bounded by \(\rho^{-r}\mathrm{Pf}(C(M+\rho J))\). No spinor-coordinate truncation of the original exact coefficient is needed when \(J\) contains its actual finite support. The same determinant comparison majorizes the shifted Pf by
\[
 p_0 \exp(C\mathcal C_0 k+\tfrac12\rho\|M_0^{-1}J\|_1).
\]
The source projector can be chosen coordinate-supported on the full spin/color source support so it is independent of varied orientations and preserves Majorana structure. The extra trace cost is \(O(\rho\,\mathrm{rank}(J))\) at flat physical reference by the free column estimate. For a gapped retained pivot it is \(O(\rho\,\mathrm{rank}(J)/\sigma_0)\). Spatial sums retain the separate sum of exact termwise norms and their normalization; this result is **not** a bound in a possibly canceling Ward denominator.

For the lower bound on the conditional original unshifted normalizer, use a real radial cap of radius \(\delta\) in the \(3k\) Lie variables around the same repair \(U_0\). On a fixed large complex disk about each radial parameter, perturbing these \(k\) links costs \(O(k\delta)\) in reference-weighted trace norm by the same resolvent proof: no low-mode shift is required in this small complex cap because the entire Wilson sign contour at the reference remains available. For a retained pivot also choose \(\delta\lesssim b^{-1}\) so rooted complex link paths stay bounded; the projection difference is rank \(O(k)\) and norm \(O(b\delta)\) before multiplying by \(\alpha\). Apply the elementary one-variable Taylor/Lagrange radial lower bound from the thermal note to the function \(f(t)=\mathrm{Pf}(CM(t))/p_0\), whose value at zero is exactly one and whose disk upper is \(e^{C\mathcal C_0 k\delta}\). Its real nonnegativity and the \(t^{3k-1}\) Haar radial factor give a lower repair-cap mass, relative to the exact reference weight, of at least
\[
 \exp[-C k(1+\mathcal C_0\delta+\beta\delta)]\delta^{3k}.
\]
The Wilson score variation on the cap is \(O(k\delta)\) by bounded local incidence. With \(\delta=c/(\beta+b)\), this is a local \(O(k\log(\beta+b))\) entropy penalty; at a stationary smooth reference one may improve the Wilson variation quadratically. The exterior is held literally fixed throughout. Integrating all candidate values in a bad set for which the actual Wilson deficit exceeds the reference by \(G\) now yields
\[
 \frac{\int_{\rm bad}|F_{\rm original}|e^{-c_W\beta\mathscr E}}
      {\int_{\rm all}p(U)e^{-c_W\beta\mathscr E}}
 \le C_F\rho^{-r}
 \exp[-c_W\beta G+C k\mathcal C_0+C k\log(\beta+b)
                       +\tfrac12\rho\|M_0^{-1}J\|_1],
\]
with the factor appropriate to each actual Wick/contact coefficient. The ordinary conditional probability is obtained by setting \(r=0,J=0,C_F=1\). For fixed-size spectator rank and a repair costing \(k=O(m)\) links and recovering \(G\gtrsim m/b^4\), the conditional bad-event ratio tends to zero at a rate exponential in \(\beta m/b^4\) if its comparison class has \(\mathcal C_0=O(b)\) and \(\beta/b^4\gg b+\log\beta\); the flat original physical comparator needs only \(\beta/b^4\gg\log\beta\).

The missing piece for ambient B08.5 is still the actual excitation/cofactor-weighted frequency of such exterior-compatible repairs, including the reference endpoint-column bound or high-shell conditioning, not a candidate spectral gap. Some cold repairs may sit in a nonzero-index sector with \(p_0=0\). Even a rank-\(r\) local source shift remains identically zero there when the protected Dirac nullity exceeds \(r\). The reference normalization is therefore substantive and cannot be imposed on every exterior by citing local flatness. This comparator and physical conditional tail do not prove a gauge-integrated signed score change.
