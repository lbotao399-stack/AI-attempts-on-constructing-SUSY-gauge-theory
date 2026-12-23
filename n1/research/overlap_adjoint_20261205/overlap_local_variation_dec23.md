# Fermionic part of the overlap transformation on physically weighted products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap E12 at D03 and E09.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the local product, masses, normalizations and norm](overlap_local_products_dec23.md)
at **bb2e11c7bc1b4daf3f5fcfd322226cab6f2b2bfd**.

## 1. Fixed-position derivation

Use exactly the fermion shift of
[Ward (11), (14)–(16)](ward20_current_and_defect.md).
With smooth commuting spinor $\xi$ in a fixed physical box and
the antiperiodic continuation in time, the odd derivation
$Q_\xi^\lambda$ fixes links and has
$$
 Q_\xi^\lambda\lambda^i(x)=\frac2g\gamma(F^i(x))\xi(ax),
 \qquad
 \gamma(F^i)=\sum_{p\ {\rm positive\ planes}}\gamma^p F_p^i .
                                                                    \tag{1}
$$
Use the original orthonormal color $i$. On a chosen ordinary
gluino the physical $a^{-1/2}Q_\xi^\lambda$ replaces it by an
explicit transported clover with spin entries $2\gamma^p\xi$.
On a chosen undecorated singlet with $q$ gluinos use the sum
over slots of (1), with weight $a^{4-3(q-1)/2-2}/g$ and
spin entries $2\gamma^p\xi$ multiplying the curvature.
Take the parity sign of all preceding odd slots of the word,
including the equations and previous gluinos in that vertex.
All other vertices, including any decorated ones, are spectators.

The limit is precisely that of local products (3) with this
replacement and sign, including $-C^{-1}$ for each mixed
contact. In particular a nonzero term requires $k=Q-1$ when
$Q$ is the original count of nonequation gluinos. The bound on
the error is $o(1)\|h\|_\infty\|\xi\|_{C^M}\|\Phi\|_{C^M}$.

Indeed $a^{-1/2}a^{5/2}=a^2$ and
$a^{-1/2}a^{4-3q/2}=a^{4-3(q-1)/2-2}$. The polynomial $P$,
all paths, and the test operations on the partial contractions
are fixed under (1). Only matchings avoiding the differentiated
slot contribute. When a paired endpoint precedes the chosen slot,
removing it changes the position sign by minus and the sign for
bringing the pair through that slot by the same minus. Thus the
remaining partial contractions carry precisely the original
derivative sign followed by the matching sign on the shortened
list. Their test operators are unchanged: the count of singlet
vertices already includes the chosen one and a chosen ordinary
slot participates in no remaining edge. Equation contact signs
are taken only after this differentiation. At a fixed placement
the multiplier $\xi(ax)$ in the genuine variation is outside
the jets. The cancellation in local products §2 holds with
that bounded factor. If it is included in the test, use the
product derivative bound instead. The difference is zero on
terms with no remaining edges and $O(a\beta^D)$ in the displayed
norm on every other term by (4) there. This also proves the
version for general joint spinor tests.

## 2. A finite identity with a limiting right hand side

Let $O$ be the full ordered product with its counterterms and
terminal multiplier. For the following identity with the §1
evaluation require all singlet vertices initially undecorated.
The independent explicit clovers remain allowed. Use
$Q_\xi^\lambda|_{\rm eq}$ to select the terms on the equation
rows. Each such term replaces its row at $v$ after physical
scaling, apart from the exterior sign, by
$$
             \frac{2a}g R_v[D_m(\gamma(F)\xi)](v) .
$$
Every hopping site is included and the quadratic equation
correction is fixed. With $S$ the Euclidean action of
[the original law](overlap_edge_target_dec23.md),
$$
 \boxed{\begin{aligned}
 a^{-1/2}\langle(Q_\xi^\lambda S)O\rangle_m
 -a^{-1/2}\langle Q_\xi^\lambda|_{\rm eq}O\rangle_m
  &=a^{-1/2}\langle(Q_\xi^\lambda-Q_\xi^\lambda|_{\rm eq})O\rangle_m,\\
 Q_\xi^\lambda S
  &=\frac2g\sum_{x\ {\rm sites}}\xi(ax)^T C
                    \gamma(F(x))\cdot(D_m\lambda)(x) .
 \end{aligned}}                                                     \tag{2}
$$
Indeed Berezin integration of $Q_\xi^\lambda(e^{-S}O)$ vanishes.
The fermion term in $S$ has a minus sign and
$\gamma(F)^TC=-C\gamma(F)$ gives the other minus. The dot uses
the adjoint metric. The right side is the sum of the §1 limits.
No estimate on the two left terms separately is implied.

For a nonzero entry use the singlet
$\lambda^T C\Gamma\lambda/2$, with $\Gamma=\mathrm{chir}$
and the color metric implicit. Its skew matrix gives two
equal contributions; the internal Wick term is fixed. Thus
$$
 a^{-1/2}Q_\xi^\lambda
     \!\left(\tfrac a2\lambda^TC\Gamma\lambda\right)
       =-\frac{2a^{1/2}}g\,\xi^T C\gamma(F)\Gamma\lambda .          \tag{3}
$$
Take in order one equation, this bilinear and an explicit clover
of the same color as the equation on a positive plane $p$.
Use $h=1$. Contract the equation spin index $\alpha$ by
$C_{\delta\alpha}$. The limit in (2) is
$$
     -2K(p,p;0)\int_{\mathbb R^4}
       \big(\xi(X)^T C\gamma^p\Gamma\big)_\delta
                      \Phi(X,X,X)\,d^4X .                          \tag{4}
$$
Besides the $-2$ of (3), passing the equation gives minus and
the mixed contact gives minus. The covariance is positive and
the matrix multiplying the spinor is invertible. This calculation
fixes a nonzero graded gluino-shift contact for the original
half overlap. The gauge-link derivation, massless trajectory
and full renormalized transformation law remain separate.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
