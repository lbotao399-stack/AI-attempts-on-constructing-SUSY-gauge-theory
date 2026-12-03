# Oriented comparison in the complete native Wronskian scale

Use the original integrated two-component columns $c,\tau,s$ on the same signed law and at the same physical clock. The full centered current slope, denoted $d$ in the [connected Ward calculation](x2a_connected_ward_schur.md) and $u$ in the transport chart, is $d=s+2\tau=(\partial_0^cc_2,\partial_0^cc_1)$. In common vacuum units the accepted Wronskian and the numerator are $W=\det(c,d)$ and $P=\det(\tau,d)=\det(\tau,s)$. [Native source chart](su2_signed_Ward_transport.md) · [Current equations (10), (12), (22)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e29f4c008f45ef84958ac43ecf7689e26127646a/n1/research/november_b08_ward_sign_20261202/gram_changed_source_20261202/residual_gram_ward_orientation.md)

Take $c_\pm=c_2\pm c_1$, $d_\pm=d_1\pm d_2=\partial_0^c(c_2\pm c_1)$ and $\tau_\pm=\tau_1\pm\tau_2$. At $c_\pm>0$ put $g_\pm=-d_\pm/c_\pm$ and $r_\pm=\tau_\pm/c_\pm$. Expanding both determinants gives
$$
 2W=-c_+d_--c_-d_+=c_+c_-(g_++g_-),\qquad
 2P=d_+\tau_--d_-\tau_+=c_+c_-(g_-r_+-g_+r_-).
$$
If $W>0$, set $x=(g_+-g_-)/(g_++g_-)$. Then
$$
 \frac{2P}{W}=r_+-r_- -x(r_++r_-).
$$
The exact negative sign condition is $r_+-r_-<x(r_++r_-)$. A sufficient condition is $r_--r_+>|x|\,|r_++r_-|$. Individual slope signs may differ. Check $c_\pm$ and $W$ in the actual common law before division, including when using a signed complement.

If both slopes are negative in every component $i$ of a decomposition with positive mixture weights $w_i$, take $p_{i,\pm}=-d_{i,\pm}>0$ and $v_{i,\pm}=\tau_{i,\pm}/p_{i,\pm}$. The independent histories give
$$
 2P=\sum_{i,j\;\mathrm{mixture\ components}}
 w_iw_jp_{i,+}p_{j,-}(v_{i,+}-v_{j,-}).
$$
Thus $\max_i v_{i,+}<\min_j v_{j,-}$ includes both mixed terms as well as the self terms. Without these sign premises the unscaled [complement determinant](../majorana_elimination/ward_cap_oriented_complement_test.md) remains available.

**Earlier supercurrent comparison.** The [initial calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e6e081afbfbe0475683c86048bb9875173ebf8af/n1/research/openai_november_reproduction_20261201/ward_mass/WARD_SAME_CLOCK_ORIENTED_WRONSKIAN.md) used $s_2\pm s_1$ and $\tau_2\pm\tau_1$. Its two-by-two expansion and its direct sector sign test are valid in those coordinates. Its ratio denominator is $c_1s_1-c_2s_2$. For example the algebraic data $c=(0,2)$, $d=(-1,0)$ and $\tau=(0,-1)$ give $s=(-1,2)$, $W=2$, $P=-1$ and $c_1s_1-c_2s_2=-4$. The native Wronskian positivity result provides no sign for that denominator. No physical sector separation is established here.

OpenAI Codex for Li Botao, Issue 107. Separate internal OpenAI Codex reviewer `scope_review` rederived both determinants and the sector orientation. Exact enumeration on all 15,625 six-tuples with integer entries from $-2$ through $2$ verified the unscaled identities. All 1,050 tuples satisfying the division premises also verified the strict sign equivalence.
