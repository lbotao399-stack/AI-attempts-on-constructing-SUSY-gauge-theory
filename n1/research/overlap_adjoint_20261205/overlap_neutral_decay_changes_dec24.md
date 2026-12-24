# Logarithmic changes across distinct frozen regions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [freeze §§1–3](overlap_neutral_decay_freeze_dec24.md)
through **8ace0b6652442dd086e19afbe5c7be0f6f31f490**.
We keep its paired data fixed in each comparison.
Denote the change from one assignment of $I_i$ to the
other by $\Delta_i$. Use $\partial_e$ for a unit real
derivative in a remaining hard logarithm with starting
cell $x(e)$. All estimates include doubled balls.

## 1. The two bounds needed for a swap

Write $\mathcal L=\log p$. There are constants $C,c>0$
such that for two remaining links $e,f$ and distinct
components $I_i,I_j$,
$$
 \boxed{\begin{aligned}
 |\partial_e\mathcal L|&\le C b^{10},\\
 |\partial_e\partial_f\mathcal L|
        &\le C b^{10} e^{-c d(x(e),x(f))},\\
 |\Delta_i\partial_e\mathcal L|
        &\le C b^{10}
                  \sum_{X\in I_i\ \mathrm{cells}} e^{-c d(X,x(e))},\\
 |\Delta_i\Delta_j\mathcal L|
        &\le C b^{10}
           \sum_{\substack{X\in I_i,\ Y\in I_j\\\mathrm{cells}}}
                                      e^{-c d(X,Y)} .
 \end{aligned}}                                                      \tag{1}
$$
Here $d=d_b$. The last estimate cannot be obtained by a
uniform lower bound on all four Pfaffians.

First, the difference or derivative of $L_b$ with one
or two changes has a block estimate given by a sum of
chains through the changed cells. For a single change at
$X$ and block ends $Y,Z$, this is
$C e^{-c_0(d(Y,X)+d(X,Z))}$. For two insertions visit
both cells in either order. Sum over $X$ in the changed
component for a whole swap. Indeed use the
[Wilson contour differences §2](overlap_hard_correlations_kernels_dec24.md),
blob **099f90d347f5882d43dd7e5070e5dfe33868b49b**.
The Wilson resolvents have bounded norm and exponential
cell-block decay by conjugation in the cell distance.
The stencil change at a whole cell has bounded operator
norm by bounded fine incidence, even for arbitrarily many
changed links in that cell. Its mixed difference on
disjoint components is zero. The product rule inserts
the marked stencils between resolvents. A repeated derivative
may also hit a single stencil twice. Integrating the
fixed contours gives the asserted bounds, since the
tree-frame $Q_b$ is unchanged. The same block estimates
hold for $L_b$ with no insertion.

In a chain also containing at most three inverses, use
[inverse (2)](overlap_neutral_decay_inverse_dec24.md) at the
corresponding corners. If the chain visits a remaining
cell or visits two different components, each height at
an inverse endpoint is at most the full chain length.
Indeed the remaining cell has height zero. In the other
case, if an endpoint has positive height, one visited
component is different from its own. A ball contributing
that height cannot extend into that component.
Hence the three positive exponents together cost at
most $3\alpha/1000$ times the length, choosing $\alpha$
in the inverse proof below the Wilson decay rates.
One can decrease $\alpha$ in that construction and
increase $M$ before fixing the data. Keep a fixed
fraction of the remaining exponent for the distances
between the prescribed locations. Sum all free intermediate
cells and any free ends by the absolute exponential sums
on the four-dimensional graph. For the trace norm sum
the block trace norms, using at most $12b^4$ times the
operator norm of each block. Together with $C b$ per
inverse the cost fits $C b^{10}$. All such chains have
bounded length in number of matrices.

For the first three lines of (1) use
$\partial\mathcal L=\tfrac12\operatorname{Re}
 \operatorname{Tr}(L_b^{-1}\partial L_b)$ and
the inverse difference
$L_1^{-1}-L_0^{-1}=-L_1^{-1}(L_1-L_0)L_0^{-1}$.
All chains meet the remaining cell. For the last line
denote the four values of $L_b$ by $A,B,D_1,D_2$ in order
$00,10,01,11$. Set
$$
 U=B-A,\qquad V=D_1-A,\qquad W=D_2-B-D_1+A .
$$
Then, without commuting any factors,
$$
 \begin{aligned}
 D_2-B A^{-1}D_1&=W-U A^{-1}V,\\
 \frac{\det D_2\det A}{\det B\det D_1}
   &=\det[1+B^{-1}(W-U A^{-1}V)D_1^{-1}A].
 \end{aligned}                                                       \tag{2}
$$
Both correction chains visit the two different components.
Use $\log|\det(1+T)|\le\|T\|_1$ by the exterior power
expansion, with trace norm on the right. Interchange the
two choices of the first sign and repeat to bound the
negative logarithm. Taking half gives the last line of
(1). No path in the gauge domain between the alternatives
has been assumed.

## 2. Retained fields and the inverse inside a component

Write $B$ now for the retained skew matrix in target (3),
$$
       B=C'(1-t_b Q_b L_b^{-1}Q_b^T)/c_b .
$$
On the two actual histories and every filling above
$\|B\|\le6$. Indeed for $v=L_b^{-1}Q_b^T w$,
$t_b\|Q_bv\|^2\le\operatorname{Re}\langle Q_bv,w\rangle$.
For a single entry $F=B_{uv}$ with ends at cells $Y,Z$,
$$
 \begin{aligned}
 |\partial_e F|&\le C b^2 e^{-c[d(Y,x(e))+d(Z,x(e))]},\\
 |\Delta_i F|&\le C b^2
       \sum_{X\in I_i\ \mathrm{cells}}
                    [e^{-c d(Y,X)}+e^{-c d(Z,X)}].
 \end{aligned}                                                       \tag{3}
$$
Use the inverse derivative meeting the remaining cell in
the first line. In the second, if either end lies in $I_i$,
use the bound by twelve directly. Otherwise a chain containing
an end in a different component or a cell of height zero
also visits $I_i$. Apply the same calculation as for (1)
without a trace and use the two coisometric factors.
This avoids bounding a raw inverse at two ends deep
inside one rough region. Products of entries satisfy the
sum of these bounds, with the other factors bounded by
six, by the product rule or telescoping.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
