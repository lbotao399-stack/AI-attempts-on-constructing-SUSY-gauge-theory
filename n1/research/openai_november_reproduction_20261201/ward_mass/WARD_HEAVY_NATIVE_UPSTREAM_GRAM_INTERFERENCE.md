# Heavy AP high incoming channels: exact interference obstruction and upstream certificate

Use the original one-link kinetic \(K_\beta\), its dimension projections \(P_\ell,Q_\ell=1-P_\ell\), and the exact unsymmetrized coherent slice from the preceding spin-leakage packet. These are link-local form statements acting before the original gauge projection, which commutes with \(K_\beta,P_\ell\). All comparisons of actual source tensors must use their same orientation and AP vacuum normalization; no ratio of auxiliary bulk pressures is introduced here.

## Exact weighted projection loss, including an adjacent native kinetic factor

Freeze the exterior and first take the scalar spatial factor \(f_s(u)=e^{s\cos\phi}\), \(s\ge0\), with class angle measured from its staple center. In \(L^2(SU(2),f_s\,du)\), among \(w\) satisfying \(P_1w=1\) the exact minimum is
\[
 \inf\int f_s|w|^2\,du=\left(\int f_s^{-1}\,du\right)^{-1},
 \qquad
 w_*=f_s^{-1}/\int f_s^{-1}\,du .
\]
This is equality in weighted Cauchy--Schwarz. The constant projected endpoint on its own has squared native slice norm \(\int f_s\), so its Gram divided by the unprojected endpoint's Gram can be exactly \((\int f_s)(\int f_s^{-1})\). Haar central symmetry gives equality of the two factors; the exact Haar density / Laplace integral gives growth \(\asymp e^{2s}(1+s)^{-3}\). In fact this is the exact squared norm of \(P_1\) in the weighted space. For a bounded positive fiber density \(A\) on a frozen finite Fock space, the general constrained optimum at \(P_\ell w=g\) is
\[
 \inf_{P_\ell w=g}\|A^{1/2}w\|^2
   =\langle g,(P_\ell A^{-1}P_\ell)^{-1}g\rangle
\]
on the projected space: write \(w=A^{-1}P_\ell(P_\ell A^{-1}P_\ell)^{-1}g+z\) with \(P_\ell z=0\); the cross term vanishes in the \(A\)-form. The finite-link Fock form equivalence to a frozen \(F_0\) means the scalar exponential obstruction cannot be removed merely by that local relative positive comparison.

Every finite Fourier polynomial on the varying link is in the exact range of \(K_\beta^a\), for every \(a>0\), since all its Bessel multipliers are nonzero. Approximate \(w_*\) in the weighted or uniform norm by finite central character polys, preserving \(P_1w=1\), then choose the corresponding exact finite inverse input \(h=K_\beta^{-a}w\). The large projection ratio therefore persists despite an adjacent native \(K_\beta^a\), unless something quantitatively bounds the allowed \(h\). To see the same sharp issue in a gauge-covariant collar, write the class variable as the trace of \(u\) times a fixed open staple (or the actual normalized nonzero staple sum). The trace and its finite character polys are invariant under simultaneous endpoint gauge actions on the link and its staple. This asserts a collar obstruction for arbitrary test tensors, not a counterexample for the actual long-clock Ward endpoints.

## Absolute propagated kinetic tails alone are insufficient for a sharp defect

Let \(\lambda_d\) be the native positive kinetic eigenvalue, \(\mu_d\) the sharp bad class multiplier of the actual temporal cutoff. Along the prior infinite subsequence with \(|\mu_d|/\lambda_d\to\infty\), consider an endpoint with orthogonal kinetic components \(w_d=e_1+|\mu_d|^{-1/2}e_d\), each \(e_i\) unit of dimension \(i\). Then its ordinary incoming kinetic high Gram is \(\lambda_d/|\mu_d|\to0\), with full kinetic Gram tending to \(\lambda_1\), whereas its \(|K_\mathrm{bad}|\)-weighted high Gram is identically one. Again \(w_d\) is in the range of any fixed \(K_\beta^a\) with a finite inverse input. On the physical gauge space one can use the closed plaquette spin networks of dimensions \(1,d\), or evaluate the same per-link comparison before rest-link factors; common rest-link positive weights can be incorporated in the normalization of the two inputs. Consequently qualitative smallness of the actual propagated *ordinary kinetic* tail would not, without an adequate quantitative rate in dimension or an upstream norm, control the sharp-cut tail. This does not say that the actual physical source sequence has such adversarial amplitudes.

## A sufficient actual upstream diagnostic

Write \(\bar K=K_\beta/\lambda_1\), \(w=\bar K^a h\) with \(a>0\), and keep \(A=f_s F(u)\) and the same exterior frozen \(F_0\). Hilbert-space, rather than scalar, endpoint choices and Hilbert–Schmidt column sums work in every estimate. Since \(F_0\) is independent of this link and \(F(u)\preceq C F_0\),
\[
 \|A^{1/2}Q_\ell w\|
 \le C e^{s/2}\bigl(\lambda_{\ell+1}/\lambda_1\bigr)^a\|F_0^{1/2}h\|.
\]
Therefore both the reported projected amplitude and its interference with the incoming high part can be controlled in the full native slice norm if the **same endpoint's** ratio \(e^{s/2}\|F_0^{1/2}h\|/\|A^{1/2}w\|\) is small enough to multiply the kinetic tail. This applies after integrating all frozen exterior variables using common norms: put the exterior-dependent \(e^{s/2}F_0^{1/2}\) inside the upstream Gram. With \(\ell/\beta\) fixed small, a subexponential-in-\(\beta\) allowance for that ratio is sufficient by the exact kinetic Bessel tail. There is no apparent operator-only guarantee of this allowance, by the examples above. On the actual trace it is one specific one-step upstream reflected Gram with the same currents, not a whole-volume free-field ratio.

An alternative single-link certified optimization retains the kinetic penalty rather than dropping it. Set
\[
 W_\eta=A+\eta e^s F_0^{1/2}\bar K^{-2a}F_0^{1/2},\qquad \eta>0 .
\]
Use the positive form and its bounded inverse. For fixed \(g=P_\ell w\), the infimum of the combined true local slice norm plus \(\eta\) times the exact upstream norm squared equals \(\langle g,(P_\ell W_\eta^{-1}P_\ell)^{-1}g\rangle\) by the same weighted projection proof (or first truncate all spin dimensions, then pass by the closed form). It separates a measurable upstream budget and a local one-link Schur calculation. Finite-dimensional estimates of \(P_\ell W_\eta^{-1}P_\ell\) are controlled by the diagonal \(\eta \bar K^{-2a}\) outside the computed spin range. No original AP current-relative budget, heavy sign, or score gain is asserted.

The last Schur diagnostic is explicitly finite-certifiable. In the \(F_0\) frame \(A'\preceq C e^s I\). Truncate at \(P_L\supseteq P_\ell\), let \(G_L=P_L W'_\eta P_L,\ Q_L=1-P_L\). The off-diagonal of the regularized form comes only from \(A'\), and \(Q_LW'_\eta Q_L\succeq \eta e^s\bar\lambda_{L+1}^{-2a}\). Hence the exact inverse compression satisfies
\[
 G_L^{-1}\preceq P_L(W'_\eta)^{-1}P_L
 \preceq (G_L-\delta_L I)^{-1},\qquad
 \delta_L=C^2 e^s\eta^{-1}\bar\lambda_{L+1}^{2a},
\]
as soon as \(G_L-\delta_L I\succ0\), which follows for all large \(L\) since \(G_L\succeq\eta e^sI\). Apply the exact Schur complement with bounded off-diagonal and the positive unbounded diagonal tail; alternatively use finite truncations above \(L\) and monotone closed-form convergence. Compressing this interval to \(P_\ell\) and inverting yields exact outer bounds on the combined obstruction with only low finite-link data and an explicit factorial tail. It still requires a measured same-history upstream budget to be useful for Ward.
