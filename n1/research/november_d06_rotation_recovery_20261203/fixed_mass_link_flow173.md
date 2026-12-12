# R173: actual fixed-mass one-link oriented response from orbit coarea

D06 Issue #300 / PR #303, Renko6626, native ChatGPT Astra. Original
Wilson–Majorana with AP temporal/P spatial spin, parent
77191d4414e52623f41af7b62be738d2ff8e2772, frozen criterion
496b64b7c802cf87e13431a8b22630ea45a352a2. Use the exact R172
G=D_{v,ℓ}>0, r=P/G signed, sharp M_u, and original Boltzmann
weight \(\exp(-\beta E_W)\). ℓ≥1, 0<v≤u/4, u≤1.
The comparison is at a single fixed actual real mass profile.

## Result: genuine link-fiber estimate, no mass average

Fix any exterior of a single link e, let X be any unit-speed
left link generator (it may depend on the fixed exterior), and
integrate with e's original Haar \(dU_e\). Then uniformly,
\[
 \int e^{-\beta E_W}G\,|\partial_X r|\,dU_e
 \le C_\ell e^{C\beta u}\frac v{u^2}
                  \int e^{-\beta E_W} M_u\,dU_e .             \tag{1}
\]
For any nonnegative spectator independent of that link, integrate
the same estimate against the remaining Haar factors. Divide by
the actual signed \(Z>0\), giving its true clipped ratio
\({\cal B}_u=Z_u^{sharp}/Z\) times the appropriate clipped-normalized
spectator expectation; the ratio is not assumed proved small.

## Proof

Use the Haar-preserving link flow \(\Phi_t(U)_e=e^{tX}U_e\), with
generator normalized so its adjoint rotation has angular speed
one. Everything below is at fixed exterior and fixed initial U.
The forward adjoint change has output in the fixed two-plane
orthogonal to the rotation axis; the backward change has
output in its inverse-transported fixed two-plane. The
rank-two Wilson spin projectors give a fixed combined output
subspace of dimension ≤8 for H(t)−H(0), after the same local
onsite spin factors. Both changed hops are Laurent polynomials
in z=e^{it} of orders at most one. By determinant multilinearity
in a basis adapted to that fixed range, for each real energy y,
det(H(t)−y) is Laurent of exponents [-8,8]. It cannot vanish
identically except possibly at the finite spectrum of H(0).
Multiplying by z^8 gives a polynomial of degree ≤16, hence
at most 16 zeros on one period, including multiplicity.
At a multiple eigenvalue level the number of crossing branches
is at most the vanishing order, as in the mass coarea proof.
Thus for |t|≤h≤1/4 the same one-dimensional area formula gives
\[
 \int_{-h}^h \sum_j f_v(\lambda_j^2)
                     |\lambda_j'|\,dt \le C_\ell v .
\]
Neither analyticity of the cutoff nor invertibility of H is
required for the level count. If P vanishes identically on
an orbit the oriented derivative is zero there. At all other
zeros extend the derivative by the R172 adjugate.

On the orbit, R172 cancels the chosen paired singular value
with the factor of P, giving
\(\int G|\partial_t r|/M_{u,t}\,dt\le C_\ell v/u\).
Also \(\log M_{u,t}-\log M_{u,0}\le C|t|/u\) by the
trace-norm Lipschitz argument of the mass note:
∥H'∥_1≤C since only the fixed number of bounded hops move.
The action satisfies \(|E_W(\Phi_t U)-E_W(U)|≤C|t|\)
because just the finitely many incident plaquettes can change;
there is no volume factor. For each t, Haar invariance and
the action bound give
\[
 \int e^{-\beta E_W(U)}(G|\partial_X r|)(U)\,dU_e
 \le e^{C\beta h}\int e^{-\beta E_W(U)}
         (G|\partial_X r|)(\Phi_tU)\,dU_e.
\]
Integrate t and use the two orbit bounds by Fubini, then choose
h=u/4 to obtain (1). The flow composition law makes the orbit derivative
exactly the same single-link X direction at the shifted fields.

If the integrand also has a bounded nonnegative same-link
spectator w, the same proof works with
\(\sup_{|t|\le h}w(\Phi_tU)\) in the sharp right side (take a
measurable orbit supremum, e.g. for continuous w). Thus a
coefficient constant along its link can be kept precisely,
not replaced by a global cutoff bound. In R172's Haar interface,
for such exterior-dependent vector components Y_e in a fixed
orthonormal axis basis, the signed angular correction is priced by
\[
{\cal B}_u\left[C_\ell e^{C\beta u}(v/u^2)
       \sum_e E_{\mu_u}|Y_e|+E_{\mu_u}|R|\right],
\]
with harmless axis constants. For general coefficients the
orbit-supremum cost must actually be paid. This is different
from the simultaneous ℓ² gradient bound and is not automatically
better on extensive profiles.

At u=λa, a∼N^-1/2, v∼(log N)^2/N_min and bounded actual
\({\cal B}_{\lambda a}\), a physically scaled single-link
direction uX has original-unit bound \(O(a\log^2N)\);
βu is small on the logarithmic calendar. This is a fixed-mass
annealed flux gain, also on each held link fiber *in clipped
units*. There is no extension to a pointwise slope, a
physically tuned proof of \({\cal B}_{\lambda a}\), a small
primitive for the actual R160 observable, or the covariance
of retained exterior means. No artificial density change
or selected mass averaging was used.
