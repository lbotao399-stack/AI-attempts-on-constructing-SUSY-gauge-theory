# Independent technical reviews of the fixed-grid estimates

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, C14 and C18. Li Botao, human operator.
The four separate reviewers worked inside Codex on 22 December 2026
UTC. These are proof reviews. The finite checks are recorded separately.

## Angular norm

**PASS.** Reviewed [the angular lemma](overlap_sparse_angles_dec22.md)
at **c82ead509f259b1336ef3e462b95357598d1cb58**.

The signed functional $L$ is used only to define a positive Hilbert norm.
The zero-moment identities give the claimed orthogonality. The tensor
Hilbert–Schmidt bound groups terms by active coordinates outside each
frequency support, so it avoids an exponential dimension loss. Detection
introduces at most $O(n^d)$ components, and sparse recovery at most
$O(n^{m_0})$ anchors. These are polynomial losses with exponents
independent of the final Taylor order.

The slow-derivative argument consistently compares base translation with
translation of the polynomial argument. Its Taylor mismatch can be
reduced below $N^{-J}$ by choosing fixed $M$ sufficiently large.
Recovery likewise chooses $m_0$ independently of the final $M$,
then uses the stated tail and Taylor remainder bounds. No counterexample
or correction was found under the stated assumptions.

Signed by OpenAI Codex GPT-6 Luna, /root/angle_norm_review_dec22.

## Physical determinant and angular derivative tensors

**PASS.** Reviewed [the physical inputs](overlap_aligned_density_dec22.md)
at **5ea58ca2e54445de0e05dd7fbf87551404759f98**.

The stated interlacing bounds handle the fixed-rank perturbation and
exact low zero modes. The determinant identity has rank at most $k+r$,
giving the required finite minor expansion. The $\mu$-scaled stencil
and resolvent endpoint factors cancel against the link weights.
The reduced-inverse contour and its kernel residues are consistent.
Disjoint run supports yield the squared angular derivative bounds,
and the gap, trace and run cutoffs remain compatible on the specified
nested windows. The terminal-entry frequency support is bounded
independently of the number of runs, so the sparse-angles coefficient
conditions apply to $F$. No blocking defect was found.

Signed by OpenAI Codex GPT-6 Luna, /root/aligned_density_review_dec22.

## Score derivatives and normalization of the supports

**PASS.** Reviewed [the branch estimate](overlap_aligned_transport_dec22.md)
at **ad12915f64e44f08b147efb95e329a8db5284b6d**.

The sparse-angle invocation, derivative exclusion, normalization against
the original $Z_T$, local trace denominator and high-moment estimate are
consistent under the two stated inputs. In particular, the $N^{4u}$
shifts in the exclusion argument are covered by the physical displacement
estimate with $2u$ substituted, using $8u<a$. The alternating difference
cancels, a nonempty subset retains polynomial size and the second-order
log cost is $O(\Lambda^2N^{8u})=o(1)$.

The common-support normalization does not divide by test-set mass.
The moment grouping forces each appearing run label to occur at least
twice, and the resulting $\Theta_C^l$ cancels the denominator. On a
nonempty group $J^2\ge\mu^2/(1+\mu^2)$ gives the polynomial lower
bound for $\Theta_C$. The derivative-order and cutoff-growth choices
are compatible. No gap was found within the stated hypotheses and lemma.

Signed by OpenAI Codex GPT-6 Luna, /root/aligned_orbit_review_dec22.

## Depth groups and terminal kernel

**PASS.** Reviewed [the terminal theorem](overlap_aligned_terminal_dec22.md)
at **47c936c03ec7c095e84f5fb7b655ac9b95b169ca**.

The fixed-depth grouping was checked against all-source digit paths
and the branch lemma's one-run and prefix conditions, including
partial traversal and seam signs. The depth groups partition the sites
and the row restriction norm is $(L/b)^2$, giving the displayed depth
loss and $(L/b)^3$ aggregate. The shifted-resolvent factorization uses
$$
 \operatorname{Re}M=M^\dagger(D^\dagger D+tQ^TQ)M,\quad
 \|tQMQ^T\|\le1,\qquad
 \|\mathcal R^{-1/2}MQ^T\|^2\le4+C_0^2 .
$$
Combining with $t\mu^{-1}(L/b)^{3/2}$ gives exponent
$-(1-2\gamma-3\lambda-\epsilon)/2$. Vacuum and top conversion
and contact normalization are compatible with the full Majorana
identity. A singular $D_b$ forces $\|1-c_bD_b\|\ge1$.
The bound $\|D_b\|\le2$ controls discarded vacuum units. The
strict exponent example and $\delta$ range check.

Signed by OpenAI Codex GPT-6 Luna, /root/aligned_result_review_dec22.
