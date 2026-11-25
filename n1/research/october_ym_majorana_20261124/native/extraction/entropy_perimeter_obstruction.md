# Sharpness of the entropy-only scale for thin-loop renormalization

The actual native massless logarithmic-running bound for the fine-tree comparison probability $Q$ is $\|d\mu/dQ\|_\infty\le e^{C_K N^4}$. Together with the true Haar geometry it gives [the physical macroscopic loop-angle bound](macroscopic_loop_log_running.md). Here is an explicit gauge-invariant positive family obeying that same comparison and the same fundamental admissibility, with **every** thin rectangular loop of **every** side length at most $C g$ from identity almost surely. Consequently that entropy estimate cannot imply growth with the perimeter of the order-$g^2$ lower bound on $1-\langle W\rangle$. This example tests the sufficiency of the inequalities, not the identity of the native measure.

Choose $g^2=K/\log N$. On every straight periodic line in each of the four directions take a base vertex, put $h_0=I$, and sample $h_1,\ldots,h_{N-1},z$ independently from normalized Haar on the ball of bi-invariant radius $g$ about identity. Different lines, including lines in different directions, use independent variables. In order along the line assign the links
$$
 h_i^{-1}h_{i+1}\quad(0\le i<N-1),\qquad h_{N-1}^{-1}z .
$$
Multiplication in the specified order recovers the $h_i$ and then $z$ from these links, with unit product Haar Jacobian. Thus the density of the $4V$ original links, $V=N^4$, is at most $(C g^{-3})^{4V}$. Every link has distance at most $2g$ from identity. Every line word of length at most $N$ telescopes to $h_i^{-1}h_j$ if it misses the seam and to $h_i^{-1}z h_j$ if it crosses it; a decreasing word is an inverse of the corresponding increasing word. Its group distance from identity is at most $3g$ in either case. In this frame every rectangular holonomy therefore has distance at most $12g$, regardless of its perimeter. Every elementary plaquette has distance at most $8g$, inside the original fixed admissibility threshold for all sufficiently large $N$. Its full native gauge action is bounded by $C Vg^2$ by the usual plaquette comparison.

Average the original-link law over independent site Haar gauge rotations; one may also average the base vertices over translations and the choices of increasing orientation over the axis symmetries. Denote the resulting gauge-invariant law by $P$. Its observable conclusions are unchanged. Its density in the physical rooted-tree Haar variables is at most
$$
 (C g^{-3})^{4V}(C' g^3)^{V-1}
       \le e^{C''V}g^{-3(3V+1)}.
$$
Indeed, for one fixed representative and one fixed root gauge rotation, each additional site's rotation along a tree edge must lie in a translated ball of radius $2g$ to make that edge a valid small link of the unsymmetrized sample. Integrating the allowed child rotations successively gives the displayed factor. Averaging the root rotation has total mass one. This also proves the bound in any other unit-Haar-Jacobian tree coordinates.

On the support of this law every actual independent elementary plaquette $E$ of the native comparison has distance at most $8g$. After any of the disjoint adjacent pair changes in the rectangle proof the replacing $E_{t-1}E_t$ has distance at most $16g$. The product comparison density relative to rooted Haar is therefore at least $e^{-CV}g^{-3(3V-3)}$ on this support, with four remaining Haar cycle coordinates. The same estimate holds for any rotated triangular family. Thus
$$
 \|dP/dQ\|_\infty\le e^{C V}g^{-12}\le e^{C_K V},\qquad
  0\le 1-\tfrac12\operatorname{tr}U_{\partial\square}\le C g^2 .
$$
The deterministic holonomy bound survives the independent arbitrary vertex rotations as a conjugacy-invariant statement. The last factor in the density comparison comes from the four physical cycle coordinates; it has no perimeter dependence. This example is supported on actual fundamental-admissible $SU(2)$ gauge configurations and permits full Haar cycle coordinates in the comparison. A sharper perimeter estimate for the native theory needs information about its actual gauge action and interacting Majorana determinant beyond these entropy and kinematic inputs.
