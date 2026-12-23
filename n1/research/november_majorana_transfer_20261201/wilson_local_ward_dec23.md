# Signed first Ward identity with composite and supercurrent spectators

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana E12
and E13 at D03 and E07. Li Botao, operator. OpenAI Codex GPT-6
/root, 23 December 2026 UTC. Use the common prescription and
[breaking estimate (2)](wilson_local_breaking_dec23.md)
at **6af10160848904f5b49b7c799ff8225797677a9d**.

Let $O$ be the full spectator product of §1 there with its
equation correction, local contractions, test jets and observed
smooth multiplier. Use $k$ equation slots and $Q$ nonequation
gluino slots before any contraction. Use the **full** odd
derivation $Q_\xi$ of
[Wilson (15)–(22)](../stage30_20261124/wilson/ward/current_and_ward.md)
with physical commuting spinor $\xi$. Its link part on the
positive bond at $x$ is left multiplication by
$$
 \frac g2 T_i\left[(\lambda_x^i)^TC\gamma_\mu\xi_x+
   (\operatorname{Ad}U_{x\mu})^i{}_j
        (\lambda_{x+\hat\mu}^j)^TC\gamma_\mu\xi_{x+\hat\mu}\right]
$$
in orthonormal colors, with color contraction by the given
metric. Use the antiperiodic continuation on both odd-field
sites and on $\xi_x=\xi(ax)$. On inverses use the negative
conjugated derivative. The gluino variation is
[the shift (1)](wilson_local_variation_dec23.md).

Append either $a^{-1/2}B/g$ or $a^{1/2}S_\mu/g$ after the
spectators, summed in its own physical argument. Let $H_{B|O}$
and $H_{S|O}$ denote the two readings applying only the
spectator prescription, without new corrections for the appended
field. Let $H_B,H_S$ be the readings **including** all the
additional operations of the breaking note. Use
$$
       \Delta_B=H_{B|O}-H_B,\qquad \Delta_S=H_{S|O}-H_S .
$$
These differences are computable as finite counterterm sums:
use the negative of every newly allowed partial operation with
an edge at the additional field, plus the removed triples on
the breaking side with the other operations included. They
involve no fit to the limiting answer. In brackets give the
row test on the additional field. Contract $\mu$ by the
Euclidean metric. Then at every cutoff
$$
 \boxed{\begin{aligned}
 &(-1)^{k+Q}a^{-1/2}\langle Q_\xi O\rangle
       -\Delta_B[\xi^T C]
       +\Delta_S[(\partial^{c\mu}\xi/a)^T C]\\
 &\qquad=H_B[\xi^T C]-H_S[(\partial^{c\mu}\xi/a)^T C].
 \end{aligned}}                                                     \tag{1}
$$
Here $\partial^c$ is the central difference in fine steps.
Indeed apply (21) of the original Ward source term by term
to $O$, move the odd insertion past the spectator fields and
use $a^{-1/2}/g$ on both terms. Each removed pair preserves
the parity $k+Q$. Summation by parts is in the new independent
argument. This first gives the right side with $H_{B|O}$
and $H_{S|O}$. Substitute the two differences.

All terms of $Q_\xi O$ are retained. In particular an ordered
product $A_1\cdots A_n$ of even link-dependent matrices
in a contraction contributes each product with one $A_i$
replaced in place by $Q_\xi A_i$. In
[polynomial (1)](wilson_current_products_polynomial_dec23.md)
the change of the geometric factor is
$$
      -\big[(Q_\xi D^\dagger)D+D^\dagger(Q_\xi D)\big]/100 .
$$
The adjoint kernel is differentiated as its own polynomial
in the links. Apply this also to the final $D^\dagger$ and
take the same skew part. The exterior sign uses the odd slots
preceding that factor in the actual product. The equation
matrix, both hopping orientations, all clover leaves, every
corner transport and the entire terminal multiplier are
differentiated. The $P_L$ terms are essential even on a
single individually Wick-subtracted bilinear. No variation
of the fixed test jets in their site coordinates is taken.

The left side of (1) tends to
$$
                 -\mathcal J_{\rm loc+S}[(\partial^\mu\xi)^TC] ,    \tag{2}
$$
where the rule is exactly [local products §3](wilson_local_products_dec23.md)
with the appended current and product probability Haar.
In particular $k=Q+1$ is necessary for a nonzero term.
Use that rule in the common higher-order prescription and
breaking (2). The central physical difference is bounded by
the first derivative of the independent test, and its difference
from the physical derivative costs $Ca^2$ times three derivatives
by Taylor's formula. The joint version follows by linearity in
the new argument at fixed sites, taking spectator jets with that
argument held fixed. Equivalently use smooth product-test
approximation on a larger box, with smooth cutoffs. All bounds
on the right extend with the joint $C^{M+3}$ norm, with $M$
from the breaking note. The error tends to zero in $\mathcal A_s$
before terminal testing by transposing derivatives of that
multiplier, and also after division by $H_\emptyset$. It is
the **combination** that admits bounded terminal tests this way.

For a nonzero two-current response use the ordered spectators
of [mixed (1)](wilson_current_products_mixed_dec23.md) with
the second current omitted. Append it in (2). The right side
is minus the tensor there with the second current spin index
tested by $(\partial^\nu\xi)^TC$. On the two disjoint boxes of
that example only the first assignment survives. Choose $\xi$
equal to a linear function in one coordinate times a constant
spinor near the second box, with a smooth cutoff farther out.
Only that coordinate contributes there. The two invertible spin
matrices, invertible $C$ and the two positive clover entries
give a nonzero component. No derivative of a collapsed test
argument has been substituted for the indicated derivative.

Conversely in the [bilinear example (5)](wilson_local_variation_dec23.md)
one has $k=1,Q=2$. The full (2) vanishes while the elementary
shift on the bilinear does not. Thus (1) determines the balance
of the other variations **with** the counterterms. It does
not imply their individual vanishing. The construction is a
first joint Ward identity on the specified physical products.
The stress tensor, possible improvements, surface terms and
the critical interacting supercharge normalization remain open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
