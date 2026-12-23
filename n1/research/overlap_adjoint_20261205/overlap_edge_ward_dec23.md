# Ordered first variation with the local breaking subtraction retained

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap E07.1. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. Use [the physical prescription](overlap_edge_target_dec23.md),
[the subtractions and estimates (1)–(3)](overlap_edge_defect_dec23.md)
and [the unsubtracted pole (2)](overlap_edge_pole_dec23.md).

Let $O$ be the no-current, no-breaking insertion of the prescription,
with the whole equation subtraction and all ordinary operations of
breaking §2. Take a smooth commuting four-spinor test $\xi$ in
the additional physical argument and continue it antiperiodically
in true time. Initially take a product with the other joint test.
For the external terminal factor use smooth $h(W)$.
With the odd parameter on the left, use precisely
[Ward (11), (14)–(20)](ward20_current_and_defect.md):
$$
 \begin{aligned}
   Q_\xi U_{x\mu}
     &=v_{x\mu}^i T_i U_{x\mu},\\
   v_{x\mu}^i&=\frac g2\left[
       (\lambda_x^i)^T C\gamma_\mu\xi_x+
       (\operatorname{Ad}U_{x\mu})^i{}_j
                    (\lambda_{x+\hat\mu}^j)^T C\gamma_\mu\xi_{x+\hat\mu}
                      \right],\\
   Q_\xi\lambda_x^i&=\frac2g\gamma(F_x^i)\xi_x .
 \end{aligned}
$$
Here $i,j$ are orthonormal colors, $\mu$ is the specified direction,
and $\xi_x=\xi(ax)$. For an inverse link use
$Q_\xi U^{-1}=-U^{-1}(Q_\xi U)U^{-1}$. In a path each position
is varied in order. In the equation
$$
 Q_\xi(RD_m\lambda)
      =(Q_\xi R)D_m\lambda+R(Q_\xi D_m)\lambda+R D_m Q_\xi\lambda,
 \quad Q_\xi D_m=\sum_{e\ {\rm bonds}}v_e^i X_{e,i}D_m .
$$
The kernel response is Ward (16) with its factor $1-m$.
If $F$ stacks the equation rows before $D_m$, the three changes
of the quadratic matrix are
$$
 (Q_\xi F)D_m C^{-1}F^T+F(Q_\xi D_m)C^{-1}F^T+
                                   F D_m C^{-1}(Q_\xi F)^T .
$$
Insert them in the original negative **source** correction with
the graded Leibniz rule for external odd sources, or vary each even
pair in field order. Ordinary rows use both variations and every
clover uses all four loops. Thus neither the gauge-dependent
spectator nor the row correction is frozen.

Write the contraction with a row spinor in the inserted slot
in brackets, keeping the same other tests and $h$. Then
$$
 \boxed{\begin{aligned}
 (-1)^{k+l}a^{-1/2}\langle Q_\xi(O h(W))\rangle_m
       - H_{\rm contact}[\xi^T C]
    &=H_B[\xi^T C]
               - H_S[(\partial^{c\mu}\xi/a)^T C],\\
    &=-\left(\int h\,dg\right)\mathcal J_S[(\partial^\mu\xi)^T C]
                          +o(1)
 \end{aligned}}                                                       \tag{1}
$$
on the unit test ball. The displayed $\mu$ uses the Euclidean
contraction with the current slot. The first line is exact.
The derivative on the second is the physical partial derivative
in the inserted argument.

Indeed the Haar and Berezin divergence of $Q_\xi$ vanishes by
Ward (13), and $g Q_\xi S$ is the sum of $\xi^T C$ times
$\partial^{c\mu} S_\mu+B$ by Ward (18). The original smooth
weighted integrand extends by zero. Move the odd insertion past
$k+l$ odd labels, unchanged in parity by each removed equation
pair. Apply the central difference by summation by parts and
divide by $g a^{1/2}$. This gives the first line since the
breaking with the ordinary prescription is $H_B+H_{\rm contact}$.
In particular $Q_\xi(O h)=(Q_\xi O)h+(-1)^{k+l}O(Q_\xi h)$.
All test operations are fixed scalar coefficients at fixed
positions. The true inverse-spacing term of the one-equation,
one-curvature reading is in $H_{\rm contact}$ by pole (2)
and breaking (3). A fit to its limiting coefficient would not
supply the first line.

For a general joint spinor test, apply the variation by linearity
at each tuple of the other arguments. Equivalently expand that
test in a finite sum over all lattice tuples at fixed cutoff,
each with its full spectator test jets from (2) of the breaking
prescription. The changes of the spectator test arguments in
the ordinary operations commute with the difference in the
additional argument. The triple terms are formed from the
individual slot assignments on the breaking side only.
Take the partial derivative before identifying any arguments.
The current proof in breaking §4 uses only the supremum, the
derivatives in the disjoint test operations, and a first
derivative for the final step-function approximation. These
require at most $n+1$ derivatives of its test. The central
difference divided by $a$ is uniformly bounded there by the
next derivative and differs from the physical derivative by
at most $C a^2$ times the norm three derivatives higher.
The indicated $C^M$ ball suffices. This proves the second
line uniformly with $\|h\|_\infty\le1$ for the **combined**
variation on the left. It does not bound an individual derivative
of $h$ by its supremum. Bounded nonsmooth terminal tests can be
used on the right as integration tests without differentiating
them on the left.

On tests separated from the ordinary–clover diagonals and from
the simultaneous breaking–equation–clover diagonals all additional
operations vanish eventually: the relevant physical distances
are bounded by $a(100P+\lceil\beta^7\rceil)$ on their supports.
For separated breaking alone the ordinary prescription acts
inside the spectators, with no triple. With no explicit clovers
only the original equation correction is used. There is no
field-dependent reconstruction of the fermion measure on
this direct fine-field domain. The complete overlap kernel and
its variation are retained instead. Neither (1) nor the force
moments prove a current normalization on unrestricted fields,
a physical massless limit or the supersymmetry algebra.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
