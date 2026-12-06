# The finite angular Ward residual for general physical source tests

The massive QCD path proof differentiates the positions and all spin labels together. On the original Wilson–Majorana regulator, bulk sampling error in that differentiation can be made arbitrarily high order for any fixed source degree. This leaves a specific signed distribution to bound. The [November proof audit](november_transfer.md) gives the source pins and the [finite moment certificate](finite_certificate.md) gives a direct finite evaluation procedure for polynomial insertions.

Fix an ordered roster of local physical source components, including every prescribed mixing and contact for this order. Use compact tests in one lifted chart of the AP/P torus. For clarity first use a scheme with site-sampled tests. Its distribution is
\[
 T(F)=a^{4n}\sum_{\mathbf x} K(\mathbf x)\cdot F(\mathbf x).
\]
Here $K$ is the complete component tensor of original signed normalized moments. For example it contains the factor $a^{-3}z$ and the identity mixing of each renormalized scalar mass insertion used in [the center estimate](center_average.md). No independence of the sites or fixed-configuration Pfaffian inverse is assumed. Tensor pairings are between the source and its test. Diagonal counterterms that use continuum test jets are separate known differential functionals to which the same path differentiation applies, or they can use the paid sample implementation in [the cubic contact theorem](cubic_contact.md). Affine contact changes and a running mixing that fails to intertwine the target representation must be included when evaluating the path orbit.

Consider a rotation in one plane $ij$ through angle $\theta$. Write $F_u$ for the simultaneous pullback of all arguments and dual action on all source labels at angle $u$. In an orthonormal spin frame the generator on the test is
\[
 \dot F_u=L F_u,\qquad
 L=H_{\mathrm{spin}}+\sum_{t=1}^n (x_{t,j}\partial_{t,i}-x_{t,i}\partial_{t,j}).
\]
This uses the convention $e_i\mapsto \cos(u)e_i+\sin(u)e_j$; change both orbital and internal signs for the inverse convention. $H_{\mathrm{spin}}$ includes each slot and each dual representation. For a single spinor the corresponding spin lift is $\exp(u\gamma_j\gamma_i/2)$. The central sign is kept on odd slots. Hold the actual action and physical source scheme fixed when moving the test. A change-of-variables proof that moves the action must also account for its variation, the measure divergence, and the full calibrated insertions.

For integer $q\ge1$ replace each displayed derivative by
\[
 D_{i,a}^{(q)}f(x)=a^{-1}\sum_{j=1}^{q}
 d_j\,[f(x+ja e_i)-f(x-ja e_i)],\qquad
 d_j={(-1)^{j+1}\over j}{\binom{2q}{q-j}\over\binom{2q}{q}}.
\]
Call the resulting generator $L_a^{(q)}$. These weights are the first derivatives at zero of the Lagrange cardinal polynomials for nodes $-q,\ldots,q$ (differentiate the factor vanishing at zero). All moments of orders zero through $2q$ are therefore exact on the first derivative. Taylor's integral remainder bounds the directional error by $D_q a^{2q}\|\partial_i^{2q+1}f\|_\infty$ with $D_q=2\sum_{j=1}^q|d_j|j^{2q+1}/(2q+1)!$.

Take $H$ large enough to bound each coordinate in a common compact envelope $E$ for the full orbit and its $qa$ halos, inside the chart. Let $C(E)=a^{4n}\sum_{\mathbf x\in E}\|K(\mathbf x)\|_*$, using the norm dual to the test norm. With $M$ the maximum sup norm of the indicated directional derivatives on the orbit,
\[
 |T(F_\theta)-T(F)|\le |\theta|\left[
 \sup_{u}|T(L_a^{(q)}F_u)|+
 2 n H D_q a^{2q} C(E) M\right]. \tag{8}
\]
The clock interval is between zero and $\theta$. Integrate $\dot F_u$ and use the Taylor estimate. This proof is a source-test identity even when no rotation is defined on an individual gauge configuration. Summation by parts has no surface term within the guarded chart. Centered differences are skew-transpose and the transverse coordinate multiplier commutes with each difference. The residual in (8) is exactly the pairing with the transpose of the full discrete generator on the tensor of signed coefficients, including the spin transpose and the contacts. Six successive coordinate-plane rotations suffice for any proper four-dimensional rotation by the usual Givens elimination; choose the lift or account for its central sign. For the original parity-even vacuum all odd total-degree components vanish and either lift gives the correct pairings.

For the two actual scalar insertions of the center theorem, $C(E)\le (2H+a)^8 B_1B_2$ in a cube per slot. Thus if $B_1B_2=O(a^{-p})$ one can take fixed $2q>p$ and make the orbital discretization error vanish for **all** compact tests in this sector, including nonradial relative-coordinate tests. The same calculation works for any other roster with its own proven signed polynomial distribution bound. For standard bounded mixing and mass away from $-1$ the two engineering factors alone cost $a^{-6}$; $q=4$ already pays this kinematic loss. The center argument also gives continuous simultaneous translation recovery for every compact test of these two scalars: translating the center leaves its integral unchanged, and the two Poisson errors alone remain. This translation statement allows arbitrary relative angular dependence.

**Missing estimate.** On the common tuned history one needs, for example, for each roster, plane and guarded compact envelope, an estimate
\[
 \sup_{u}|T(L_a^{(q)}F_u)|\ \le\ (\epsilon_{\rm bulk}(a,L)+\epsilon_{\rm seam}(a,L,E))\,p_E(F),
\]
and a summably controlled or vanishing Taylor error as in (8), where $p_E$ is a fixed test seminorm. One can use a uniform distribution norm on differentiated tests in place of $C(E)$. The bulk term must include the actual infinitesimal spin mixing, anisotropic action responses if derived via a Ward comparison, and diagonal angular counterterms. The seam term must be controlled for the same rotated tests in the specified physical-volume exhaustion. The sign cannot in general be removed from either term. This is a sufficient quantitative route, not a postulate about every cutoff or a prerequisite for any other proof. No small bound on the first term for the full hierarchy follows from (8), from the finite Haar computation, or from the center estimate. PR #268's prelimit variation supplies a different finite signed identity for its specified supersymmetry derivations; it does not evaluate this angular residual. [PR #268 signed variation, equation (1)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4421af32e6feb07f36907f27edde598c626f10e9/n1/research/openai_november_reproduction_20261201/continuum/X3_PRELIMIT_DOUBLE_VARIATION_EVEN_WARD_CERTIFICATE.md)
