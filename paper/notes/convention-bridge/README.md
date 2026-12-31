# Convention bridge for the author

The current formal target and its pinned source proofs use the explicit metric (g^{(+)}=\operatorname{diag}(+,-,-,-)). The author's [notation standard](https://github.com/lbotao399-stack/my-knowledge/blob/main/NOTATION.md) and [Weinberg–Srednicki source](https://github.com/lbotao399-stack/my-knowledge/blob/main/notes/20-weinberg-superspace.md) use \(\eta=\operatorname{diag}(-,+,+,+)\). The conversion can be written at the statement level while retaining the exact pinned Lean target until its corresponding equivalence is implemented.

## Physical generator and state charge

Identify the same physical contravariant four-momentum and Hilbert-space translation representation. If (P^{(+)}_\mu) denotes its covariant component in the article's source metric, the author's covariant generator is

\[
\widehat P_\mu=\eta_{\mu\nu}P^\nu=-P^{(+)}_\mu.
\]

With the common Weyl bispinor (\sigma^\mu=(\mathbf1,\vec\sigma)), the target charge algebra is equivalently

\[
\{\widehat Q_a,\widehat{\bar Q}_{\dot b}\}
=2\sigma^\mu_{a\dot b}P^{(+)}_\mu
=-2\sigma^\mu_{a\dot b}\widehat P_\mu.
\]

Use the graded field operation (Q_a\Phi=[\widehat Q_a,\Phi\}) when discussing local fields, and reserve \(\widehat Q_a\) for the state charge. The coordinate generator (p_\mu=-i\partial_\mu) and the strict intertwining rule remain as defined in the author's knowledge base. Do not interpret changing the lowered momentum convention as a dynamical change to the physical spectrum. Preserve the physical forward cone in terms of the same contravariant momentum.

## Gauge normalization

For the actual SU(2) color generators used in the old finite stencil, (T_A=-i\sigma_A/2=-it_A), where the author's (t_A=\sigma_A/2) are Hermitian. In geometric normalization
\[
\nabla_\mu=\partial_\mu+A_\mu^A\rho(T_A)
=\partial_\mu-iA_\mu^A\rho(t_A),\qquad
[\nabla_\mu,\nabla_\nu]=-i F_{\mu\nu}^A\rho(t_A).
\]
Thus the same Lie-valued anti-Hermitian curvature is (F_{\mu\nu}^A T_A=-iF_{\mu\nu}^At_A); its physical clover normalization and the prescribed lattice contact factors must be carried along, not replaced by a convention conversion. The geometric coupling sits in the action coefficient (1/g^2). A source normalized with a canonically scaled vector field is a separate conversion of the entire multiplet, not a sign flip.

The source's four-component gamma matrix, defined chirality projectors and Majorana phase must be translated as one system. This note fixes the unambiguous momentum/gauge/charge correspondences above; it does not change source gamma or physical field normalization by fiat.
