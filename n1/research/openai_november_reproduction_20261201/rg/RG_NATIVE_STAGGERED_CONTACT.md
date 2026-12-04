# Native scalar contact loses its logarithm in staggered bands

Keep the original signed retained-zero history on the strict strip and the joint Pfaffian/contact convention in [the native scalar Hessian](RG_NATIVE_SCALAR_CONTACT_HESSIAN.md). For a real onsite source direction \(v\), write \(B_v=\sum_x v_xP_x\) and \(R=A_q^{-1}\) on an angular-positive history. This note bounds its fermionic contact \(-\frac12\operatorname{ReTr}(R B_v R B_w)\) before gauge integration. The score covariance remains in its original units.

Write the fine Wilson lower form as \(H=hI+cW\), with \(W=4I-\frac12\sum_{\mu=1}^4(U_\mu+U_\mu^*)\) the unitary-transport half-Laplacian including the original AP seam, \(h\asymp\beta^{-1}\), and \(c>0\) fixed. Rescale \(c\) if the site's donor Laplacian uses another constant convention. Introduce the complementary form \(\widetilde H=(2h+8c)I-H\); it is \(hI\) plus the same Laplacian with every transport reversed in sign, not a change to the native history. Both forms are at least \(hI\). For an admitted period \(N\), use periodic phases
\[
 \omega_N=2\pi\lfloor N/2\rfloor/N,\qquad
 S_x=e^{i\omega_N(x_1+x_2+x_3+x_4)} .
\]
On even periods \(S^* H S=\widetilde H\) exactly. On odd periods, each hopping multiplier differs from \(-1\) by at most \(\pi/N\), including across the AP seam because \(e^{i\omega_N N}=1\). Thus \(\|S^* H S-\widetilde H\|\le 4c\pi/N\). At sufficiently large \(N\) in the prescribed path \(4c\pi/N\le h/2\), and
\[
 S^*H^{-1}S\preceq 2\widetilde H^{-1},
\]
with the same estimate for \(\bar S\). For real \(f\) and diagonal multiplication denoted by \(f\) as well,
\[
 \|H^{-1/2}SfH^{-1/2}\|_{\rm HS}^2
 =\operatorname{Tr}(fS^*H^{-1}SfH^{-1})
 \le 2\,\operatorname{Tr}(f\widetilde H^{-1}fH^{-1}).
\]
The Loewner bound is traced against the positive matrix \(fH^{-1}f\). It uses no commutation of a mark with the gauge-dependent form.

## A uniform estimate with only envelope gradients

Use \(G=H^{-1},\ \tilde G=\widetilde H^{-1}\), and \(K_{xy}=\operatorname{Re}\operatorname{tr}(\tilde G_{xy}G_{yx})\). This real kernel is symmetric; individual entries need not be positive. Since \(\tilde H,H\) commute, \(G\tilde G=(G+\tilde G)/(2h+8c)\) and its diagonal gives \(\sum_yK_{xy}\). The scalar heat diagonal bound on each resolvent gives \(\sup_x\sum_yK_{xy}\le C(1+\beta/V)\) for \(V=N^4\). The exact summation identity is
\[
 \operatorname{Tr}(f\tilde G fG)=
 \sum_x f_x^2\sum_y K_{xy}
 -\frac12\sum_{xy}(f_x-f_y)^2 K_{xy}.
\]
For the second term both resolvent block norms are dominated by the same periodic scalar continuous-time random-walk Green function \(g_h(z)=\int_0^\infty e^{-ht}p_t(z)\,dt\), up to fixed fiber dimension in the trace. This is the path expansion with unitary transports (including the signed seam or complementary signs) estimated in norm. Translation invariance is invoked only of the scalar upper bound. Write \(d(z)\) for minimum lattice path length to displacement \(z\); for any fixed shortest path,
\(\sum_x(f_{x+z}-f_x)^2 \le d(z)^2\sum_{x,\mu}|\nabla_\mu f(x)|^2\) by telescoping, Cauchy and periodic translation. Also
\[
 \sum_z d(z)^2p_t(z)p_s(z)
 \le C\min(t,s)[(1+\max(t,s))^{-2}+V^{-1}].
\]
Indeed the return kernel supremum at the longer time has the displayed upper bound, while the distance-squared expectation at the shorter time is bounded by \(C\min(t,s)\), using the unwrapped nearest-neighbor walk before reducing modulo \(N\). Integrate in \(t,s\); on \(0\le s\le t\), \(\int_0^t s\,ds=t^2/2\), then use \(t^2/(1+t)^2\le1\). This proves
\[
 \sum_z d(z)^2g_h(z)^2\le C(h^{-1}+V^{-1}h^{-3}).
\]
Consequently, uniformly over original gauge/terminal histories,
\[
 \|H^{-1/2}B_vH^{-1/2}\|_{\rm HS}^2
 \le C\big[\|f\|_2^2+(\beta+\beta^3/V)\|\nabla f\|_2^2\big]
 \quad\text{for }v=f\cos(\omega_N\textstyle\sum x_\mu)
 \ \text{or }v=f\sin(\omega_N\textstyle\sum x_\mu).
\]
Here use the triangle inequality between \(Sf\) and \(\bar Sf\); the \(\beta/V\) in the first term is absorbed uniformly along the given path. The same estimate, with the sum of right sides times a fixed factor, holds for sums of the sine and cosine modes with separate real envelopes. For a constant envelope, there is no logarithm. For slowly varying envelopes satisfying \(\|\nabla f\|_2\le C_0\beta^{-1/2}\|f\|_2\), only an \(O(1)\) squared bound remains. These are staggered/lattice-high-momentum directions, not constant physical mass or an arbitrary real source.

With the donor's normalized accretive inverse contraction, apply trace Cauchy to bound the mixed fermionic contact in terms of the two displayed norms. Signed Hessian restoration is unaltered: it has error \(O(e^{-c'\beta^2})\|v\|_2\|w\|_2\), and its positive angular score covariance contributes no adverse diagonal sign. Thus the original signed pressure has an \(O(1)\) semiconvex lower estimate in squared *envelope* norm for these slow staggered paths. The improvement uses the complementary Wilson spectrum and does not imply a bound on the uniform-mass contact, a gauge mixing estimate, or a critical mass history. In a joint source estimate the positive gauge/history fluctuation remains a separate input.

[Exact finite geometry and trace replay](check_rg_native_staggered_contact.mjs).
