# The gluino shift on the physical Wilson composite products

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana E12
at D03 and E09. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. Use [local products (1)–(6)](wilson_local_products_dec23.md)
at **1f922f96d6435f9b906050c20edbad75cfece5bf**. The original
signed interval, growing cubes, field orders and all test
norms are unchanged.

## 1. Component of the regulated transformation

Use the gluino part of [Wilson (15), (17)–(18)](../stage30_20261124/wilson/ward/current_and_ward.md)
with a smooth commuting spinor $\xi$ antiperiodically extended
from a fixed physical support. Denote this odd derivation by
$Q_\xi^\lambda$. It kills links, and
$$
 Q_\xi^\lambda\lambda^i(x)=-g^{-1}\gamma(F^i(x))\xi(ax),
 \qquad \gamma(F^i)=
    \sum_{p\ {\rm positive\ planes}}\gamma^p F_p^i .                 \tag{1}
$$
Here $i$ is an orthonormal color. Include the physical multiplier
$a^{-1/2}$ after taking one variation. Take the actual ordered
operator $O$ of local products §2, including the partial contractions,
the equation correction and a terminal multiplier.
For each chosen factor, take only the terms of this derivation
acting on that original labeled factor. The sign counts **all**
preceding odd slots. Removed partners cannot be varied.

On any chosen ordinary gluino, the limiting rule is to replace
the slot by a transported clover, with spin matrix
$-\gamma^p\xi$ on each plane. On a chosen vertex of (1) there
with no curvature, use the graded sum over each gluino slot,
replacing precisely that slot by $-\gamma(F)\xi$ and using
the site weight of a decorated vertex with one fewer gluino.
Use the actual clover components, with their factor $1/g$
now in that site weight. In both cases apply
[the contact rule §3](wilson_local_products_dec23.md) to the
remaining list, **after** taking the exterior sign for (1).
In particular, if $Q$ is the number of original nonequation
gluino slots, a nonzero limit requires $k=Q-1$ equations.
All other vertices, including any existing decorated ones,
remain spectators. The error in this rule is
$o(1)\|\Phi\|_{C^M}\|\xi\|_{C^M}$ in both density norms of
local products (4) before terminal testing. It also holds on
general joint tests with $\xi$ part of the chosen physical
argument, by the same chain rule.

Indeed the respective weights become
$$
 a^{5/2}a^{-1/2}/g=a^2/g,\qquad
 a^{4-3q/2}a^{-1/2}/g=a^{4-3(q-1)/2-2}/g.                        \tag{2}
$$
The covariance and all test operations in local products (3)
are fixed by $Q_\xi^\lambda$. A term obtained by varying a slot
has precisely the partial matchings on the other slots. Removing
a whole pair preserves the original derivative sign together
with the induced exterior permutation: each removed endpoint
before the varied slot changes both signs once. For a varied
ordinary slot its vertex now has no odd edges. For a singlet
vertex, the integer $z$ in the test operation already counted
it before the shift, whether it carried a curvature or not.
Hence every graph on the other slots has the same prescription
as the shifted word. There is no coefficient depending on the
other insertions.

There is one order issue. In the actual variation $\xi(ax)$
multiplies the test **after** its jets. In a product with the new
test $\xi\Phi$ it would occur inside the jets. In the first case
(5) of local products applies unchanged with an extra bounded
factor outside, term by term in the marked spinor component.
In the second it applies to the product test. Every term with
remaining edges is bounded in either case by $C\beta^D a$
times the two seminorms by (6) there. At zero edges the two
orders agree exactly. This proves the asserted rule for the
actual variation and shows that moving this multiplier through
the prescription has vanishing error.

## 2. A physical Ward combination

Now take every singlet vertex initially without curvature.
The explicit clovers, paths, correction matrix, counterterm
coefficients and terminal multiplier have zero gluino shift.
Write $Q_\xi^\lambda|_{\rm eq}O$ for precisely the terms on
surviving equation fields. For the equation at $v$ its weighted
replacement before the exterior sign is
$$
        -\frac a g R_v\big[D_W(m)(\gamma(F)\xi)\big](v).
$$
Thus no term in the Wilson hopping has been omitted.
With $S$ the full Euclidean action and the inserted odd factor
first, the following is an equality at each cutoff:
$$
 \boxed{\begin{aligned}
 a^{-1/2}\big\langle (Q_\xi^\lambda S)O\big\rangle
  -a^{-1/2}\big\langle Q_\xi^\lambda|_{\rm eq}O\big\rangle
 &=a^{-1/2}\big\langle(Q_\xi^\lambda-Q_\xi^\lambda|_{\rm eq})O
                                                      \big\rangle,\\
 Q_\xi^\lambda S
 &=\frac1g\sum_{x\ {\rm sites}}\xi(ax)^T C
            \gamma(F(x))\cdot(D_W(m)\lambda)(x) .
 \end{aligned}}                                                     \tag{3}
$$
The dot contracts the adjoint colors with the given metric.
Integrate $Q_\xi^\lambda(e^{-S}O)$ in the original ordered
Berezin measure. Its integral is zero since (1) is independent
of the gluinos. The action derivative follows from
$\gamma(F)^T C=-C\gamma(F)$ and the skew action matrix.
This proof works on the undivided integrals at every zero.
The right side has the explicit limit in §1 including all
orders of the singlets. Hence the left side has that limit as
a combination. No bound on an isolated hopping term is needed.

## 3. Nonzero transformation of a bilinear

Use $J=C\gamma_5$ of [the Wilson axial calculation](wilson_ward_axial_projection_dec22.md),
with the color metric implicit. It is skew. For
$\lambda^T J\lambda/2$ the two derivative contributions add,
and at the physical weight
$$
      a^{-1/2}Q_\xi^\lambda\!\left(\tfrac a2\lambda^T J\lambda\right)
       =\frac{a^{1/2}}g\,\xi^T C\gamma(F)\gamma_5\lambda .           \tag{4}
$$
The internal Wick term has zero shift. Take one equation first,
the bilinear second, and an explicit clover on plane $p$ last,
with the equation and clover of the same orthonormal color.
Take terminal test one and contract the equation spin index
$\alpha$ with $C_{\delta\alpha}$. The limit of (3) is
$$
       - K_1(p,p)
           \int_{\mathbb R^4}
           \big(\xi(X)^T C\gamma^p\gamma_5\big)_\delta
                                    \Phi(X,X,X)\,d^4X .             \tag{5}
$$
The minus comes from passing the equation to vary the bilinear.
The mixed entry itself has the positive Wilson sign. Positivity
of $K_1(p,p)$ and invertibility of the displayed spin matrix give
a nonzero test. Neither the finite subtraction of an expectation
nor an adjustment of the current normalization entered (5).

This computes one part of the physical variation. It does not
vary the gauge links, deduce the full supercurrent Ward identity
on this composite family or prove that the shifted bilinear
is physically normalized on a critical trajectory.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
