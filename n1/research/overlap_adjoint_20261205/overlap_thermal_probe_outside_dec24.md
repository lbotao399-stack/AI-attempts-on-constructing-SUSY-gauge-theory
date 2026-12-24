# Response outside a changed interval of arbitrary length

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use the [original law (1)](overlap_thermal_probe_target_dec24.md)
and [two buffers (1)–(3)](overlap_thermal_probe_bridge_dec24.md)
through **2b3a584a8c947cfc55ba084b401fe33023f8d52e**.
Take $e^{-B\beta}\le m\le e^{-b_0\beta}$,
$t=m/\sqrt{1-m^2}$, $\ell=1+\log\beta$ and
$d=\lceil C_1\beta^{23/16}\rceil$ there. Use its two intervals
$E_1,E_2$, both at least $d$ slices, separated by the two
length-$d$ buffers. Use the same symbols for site projections.
Let $X$ be any selection of links inside $E_1$ with endpoints
at distance at least $d/4$ from the buffers. Denote all
remaining links by $W$. In particular **all** of $E_2$ is fixed.

## 1. One fixed subspace for every interior completion

For $B_t=t^2(A^2+t^2)^{-1}$ there are a contraction
$0\le Y_0(W)\le1$ and an orthogonal projection $P(W)$
on $E_2$ such that
$$
 \boxed{\begin{aligned}
 E_2 B_t E_2 &=Y_0(W)+D(U)+F(U),\\
  0\le D(U)&\le 2P(W),\qquad \|F(U)\|\le C V^{-2},\\
 \mathbb E_m\operatorname{rank}P(W)
          &\le C N^3\ell^{53}\beta^{-21/16}.
 \end{aligned}}                                                       \tag{1}
$$
The first two lines hold on the conditional support, without
a requirement on the probability of an individual completion.
The length of $E_1$ does not enter the right hand sides.

Use the sign approximation $K$ and the Schur complement on
$E_1,E_2$ from two buffers §2 with $X_1=X$ and $X_2$ empty.
The approximation has $\|K-(A^2+t^2)\|\le V^{-2}t^2$,
and both operators are at least $t^2$. By the inverse identity
the change in the scaled inverse has norm at most $V^{-2}$.
The compression of $K^{-1}$ to the two intervals equals the
inverse of the Schur complement. Replace its off-diagonal
block by the truncated block $F_0(W)$ of two buffers (3),
with the adjoint on the other side. The changed complement
is bounded below by $t^2(1-V^{-2})$, so the scaled inverse
cost is at most $V^{-2}/(1-V^{-2})$.

The diagonal blocks are $L_1(X,W)$ and $L_2(W)$ as there.
The second diagonal block of the new scaled inverse is exactly
$$
 \begin{aligned}
 t^2 L_2^{-1}
  +t^2 L_2^{-1} F_0^\dagger
       (L_1-F_0 L_2^{-1}F_0^\dagger)^{-1} F_0 L_2^{-1}.
 \end{aligned}
$$
Take the first term as $Y_0$, the second as $D$ and project
onto the range of $L_2^{-1}F_0^\dagger$ for $P$.
The inverse in the second term is positive and the norm of
the sum is at most $(1-V^{-2})^{-1}$. The range is fixed
by $W$ with rank at most that of $F_0$, which gives (1).
This does not require a compression of $A$ to be invertible.

## 2. Additional information from the outside matrix

Let $z$ be a centered circular complex Gaussian on $E_2$
with conditional covariance $2\,1+E_2 B_t E_2$, or let $z$
consist of a fixed number of independent copies given $U$.
Then
$$
  \boxed{\displaystyle I_m(X:z\mid W)
                  \le C N^3\ell^{53}\beta^{-21/16}.}                \tag{2}
$$
Indeed compare at each field to covariance $2\,1+Y_0$.
The divergence is bounded by $C\|D+F\|_{\rm HS}^2$ as in
[passage §1](overlap_thermal_probe_passage_dec24.md).
By (1) this is at most $C(\operatorname{rank}P+V^{-3})$.
Divergences add on conditional products. Average and discard
the nonnegative divergence of the marginal given $W$.
Equivalently, under any coupling of two original fields that
agree on $W$ the expected squared Hilbert–Schmidt difference
of the two compressed matrices is bounded by the same
right side, by (1).

Here the columns on which the Gaussian is tested must lie
in $E_2$. The corresponding statement on the whole lattice
in [response (1)](overlap_thermal_probe_response_dec24.md)
has a length restriction. A projection chosen from the
fixed exterior in (1) can still depend on every exterior test.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
