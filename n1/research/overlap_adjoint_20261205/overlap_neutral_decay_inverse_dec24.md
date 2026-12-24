# An inverse on every filling passing the same local tests

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the column tests (3)–(5)](overlap_neutral_decay_columns_dec24.md)
through **6aa605cd19d605a40e29239270f950730301e73e**.
Use $d=d_b$ in cell units, and operator norms on blocks
of whole cells. All constants below are independent of the
extent of the torus. This calculation is deterministic.

## 1. A specified set of cells

Take a set $S$ of cells containing the closed 16-cell
neighborhood of every cell failing the top-level chord test
of [adaptive lift §1](adaptive_physical_block_lift.md),
blob **2df51b10acdcdfa1b69fa8c1b72b06ba11835766**.
That test inspects the faces within four fine steps and
requires adjoint chord at most $2^{-12}/b^2$.
Let $I$ be restriction to $S$, including all fine slots there.
With the original operator (2) of
[the target](overlap_neutral_decay_target_dec24.md), put
$$
       g_s=(L_b+b^{-1}I^\dagger I)^{-1},\qquad
                   \|(g_s)_{XY}\|\le C b e^{-c_0 d(X,Y)} .          \tag{1}
$$
Here $s$ marks a comparison, with no change of probability.
Use [scale (2)–(4)](overlap_growing_pins_scale_dec24.md),
blob **16580c41d92bfdf09b2ceec1fa9c615ce9e181a9**,
with the union of failed cells in the cutoff $\zeta$ there
and $I^\dagger I$ for the larger projection.
Indeed vanishing on the failed cells allows the same
local-weight inequality, and the larger projection covers
their fine $10b$ neighborhood since $d\le d_{\rm fine}/b+4$.
The norm of the whole added potential is at most $4/b$.
Conjugation at rate $\delta_0/b$ there gives (1).

For each $X\in S$ let $R_X$ be a successful radius in
columns (3), at least $K(1+\log b)$, with $K$ increased
as needed. Consider the height at a cell $Y$
$$
        h(Y)=\max\!\left(\{0\}\cup
               \{M R_X-d(X,Y):X\in S\}\right) ,
$$
where $M\ge 20$ is an absolute integer fixed below.
This function is one-Lipschitz. There is an absolute
$\alpha>0$ such that the actual inverse exists and
$$
 \boxed{\displaystyle
       \|(L_b^{-1})_{YZ}\|
        \le C b\,\exp[-\alpha d(Y,Z)+
                    (\alpha/1000)\min(h(Y),h(Z))] .}                \tag{2}
$$
The constant $M$ can be increased after $\alpha$ is fixed.
In particular a large bound deep in a component is allowed.
The bound between different components of $\{h>0\}$ has
a uniform exponential rate.

## 2. Right inverse without division on a singular field

Stack the successful vectors of (4) in columns of a matrix
$V$ with input space the fine slots in $S$. Put
$E_0=L_b V-I^\dagger$. By the number $12b^4$ of columns per cell,
$$
 \begin{aligned}
 \|V_{YX}\|&\le \sqrt{12}\,b^2 e^{\zeta R_X}
                              \mathbf1_{\{d(Y,X)\le R_X\}},\\
 \|(E_0)_{YX}\|&\le C b^2 e^{-q R_X/2-q d(Y,X)/8}.
 \end{aligned}                                                       \tag{3}
$$
Here $\zeta=q/1000$ from columns. For a block matrix $T$
write $\|T\|_\gamma$ for the larger of the maximum row and
column sums of $\|T_{XY}\|e^{\gamma d(X,Y)}$. The triangle
inequality gives submultiplicativity, including rectangular
products. Choose $0<4\alpha<\min(c_0,q/8)$, decreasing it
also below the fixed Wilson contour decay rate in cell
units. Then $\|g_s\|_{2\alpha}\le C b$ and
$\|E_0\|_{2\alpha}\le C b^2 e^{-qK(1+\log b)/2}$.
By taking $K$ large, the matrix
$$
                T=(1+b^{-1}I g_s E_0)^{-1}
$$
exists on the restricted space and $\|T\|_{2\alpha}\le2$.

Now multiply out, using $L_b g_s=1-b^{-1}I^\dagger I g_s$,
$$
 \begin{aligned}
      L_b(V-g_s E_0)&=I^\dagger(1+b^{-1}I g_s E_0),\\
      L_b\left[g_s+(V-g_s E_0)T b^{-1}I g_s\right]&=1 .
 \end{aligned}                                                       \tag{4}
$$
Thus the square matrix is invertible. There is no assumption
of a bound on the inverse used to solve the residual equation.

Choose $M$ large enough that
$\alpha(M-1)/1000\ge\zeta+5\alpha$.
Where $V_{YX}$ can be nonzero one has $h(Y)\ge(M-1)R_X$.
By (3), after multiplication of its rows by
$e^{-\alpha h(Y)/1000}$, the norm of $V$ at rate $\alpha$
is at most $C b$: use $b e^{-\alpha R_X}\le1$ by increasing
$K$ and sum a remaining $e^{-2\alpha d(Y,X)}$.
For the other contributions to (4) the unweighted-in-height
bound at rate $\alpha$ is already $Cb$.
This proves (2) with $h(Y)$. Since
$L_b^\dagger=\Gamma L_b\Gamma$ and chirality acts within each
cell, the same bound with $h(Z)$ holds. If $S$ is empty
only (1) is needed. The construction uses the tests on $S$
alone and works unchanged on any admitted completion on
which those tests and the stated covering property hold.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
