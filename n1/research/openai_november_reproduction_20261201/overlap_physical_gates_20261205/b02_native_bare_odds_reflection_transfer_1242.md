# B02: uniform bare profile odds and exact native reflection transfer

Keep the literal \(m=0\) adjoint Pfaffian, AP seam, full Wilson action and smooth collar. Let \(A\) be the sharp half-orbit support of the [massless negative square](b02_massless_native_negative_square_1900.md), of link radius \(\delta=O(1/N)\). Denote its actual reflected conditional operator by \(K\) and the native half marginal by \(\mu\). Write \(\nu\) for the exact comparison gauge law with only the nonnegative factor \(p_0\) removed. This comparison appears in an exact density inequality, not as a substitute for the native conditional operator.

## A uniform bare row estimate

Fix the opposing half and both temporal seams. Inside the macroscopic flat interior of one candidate branch, take \(M\ge cN^4\) target links in private plaquette stars, such that no plaquette contains more than one target. Freeze every other link and suppose there is a completion in that branch. At such a completion the selected stars are \(O(\delta)\)-flat, invariantly under all local gauge changes. For each selected link vary it independently in a Haar ball of radius \(b=c_0/\sqrt\beta\) around this completion. All changed plaquettes remain in the interior of the literal collar, with angle \(O(b+\delta)\), and the bare conditional likelihood on this box is at least \(e^{-CM}\) times its value at the chosen completion. This uses \(\beta b^2=O(1)\) and uniform near-identity collar bounds. It does not require any Pfaffian inverse.

Conversely for each selected link pick one wholly internal flat profile plaquette containing it. With the other three links fixed, membership in the branch forces that plaquette into an angle \(O(\delta)\) of identity, equivalently the link into a radius \(C\delta\) ball around its staple center. The entire branch in the fiber is inside the product of these balls. Each affected plaquette on the branch has angle \(O(\delta)\), so its likelihood is also at most \(e^{CM}\) times the anchor's. The ratio of product Haar volumes therefore bounds the bare conditional probability by \(e^{CM}(C\delta/b)^{3M}\). With no compatible completion the bound holds trivially. After averaging the frozen variables and summing the two branches, uniformly in the literal opposing half \(P\),
\[
 \nu(Q\in A\mid P)\le \eta_N,\qquad
 \eta_N=\exp[-cV\log N].
\]
The comparison remains valid with both seams conditioned, whenever that bare fiber has positive normalization.

## Exact massless transfer and an operator criterion

Let \(c(P)=\mathbb E_\nu[p_0\mid P]\) and \(c_*=\mathbb E_\nu p_0\). Then \(d\mu=c(P)d\nu_P/c_*\) and \(K1_A(P)\le\eta_N/c(P)\) on physical rows. The [massless thermal pressure](../overlap_uniform_weak_reflection_and_thermal_bulk/thermal_massless_pressure.md) gives \(c_*\ge e^{-CV}\beta^{-9V/2}\) in the normalization with bare partition \(\le1\). Conditional Cauchy–Schwarz in the **actual joint measure**, followed by cancellation of \(c(P)\), gives
\[
 |\langle F,KP_A G\rangle_\mu|
 \le (\eta_N/c_*)^{1/2}\|F\|_{L^2(\nu_P)}\|P_A G\|_{L^2(\mu)}.
\]
Together with the adjoint inequality this deletes the sharp-profile rows and columns at exponential accuracy on native-normalized probes whose needed bare/native \(L^2\) norm ratios are \(\exp[o(V\log N)]\). It does not assume equiintegrability of native normalized probes or an arbitrary-\(L^2\) operator-norm estimate. A genuine lower bound on the norm of a proposed strict-half probe is a separate task.

For the unrestricted operator, the [two-step return criterion](b02_native_cofactor_second_moment_return_1212.md) now gives the sufficient native condition
\[
  K^2 1_A(Q)\le \eta_N\,\mathbb E_\mu[c(P)^{-1}\mid Q].
\]
In particular a uniform reciprocal-pressure bound subexponential in \(V\log N\) on \(Q\in A\) would imply \(\|KP_A\|_{2\to2}\to0\). The unconditional mean \(\mathbb E_\mu[c^{-1}]\le c_*^{-1}\) is known by cancellation, but it does not bound a row conditional on a rare \(Q\).

Separately, a sufficient condition is a uniform native row-information bound \(D(K(Q,\cdot)\|\mu)=o(V\log N)\) on \(Q\in A\). For \(B_t=\{K1_A>t\}\) choose \(t=e^{-cV\log N}\) with a small enough constant so \(\mu(B_t)\) is still exponentially small by the native marginal profile theorem. Binary data processing gives \(K^2 1_A(Q)\le t+[D(K(Q,\cdot)\|\mu)+\log 2]/\log[1/\mu(B_t)]\), with \(K(Q,B_t)=0\) when \(\mu(B_t)=0\) for the relevant a.e. rows. Neither uniform row condition is claimed, and deletion of these supports does not prove positivity of the complement.
