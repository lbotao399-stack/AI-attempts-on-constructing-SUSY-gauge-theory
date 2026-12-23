# Retaining the signed curvature and current contacts at all elementary orders

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana
D02, E07 and E10 at C14, D03–D04 and E12. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December UTC.
Use [the common regulator, observations and norm](wilson_joint_current_target_dec23.md).

## 1. Coefficients

At $k,l,n\ge0$ take the following ordered list, with site
weights included:
$$
 a^{3/2} R D_W(m)\lambda,\quad
 a^{5/2} R\lambda,\quad
 \left\{1,\ \frac{a^{1/2}}g S_\nu,\ \frac{a^{-1/2}}g B\right\},
 \quad \frac{a^2}g R F_p .                                          \tag{1}
$$
The braces indicate no front or a single choice. There are
$k$ equation labels, $l$ ordinary labels and $n$ explicit
clovers. Each occurrence has its own site, spin and color
components where applicable. The plane $p$ can differ at
each occurrence. $R$ is the common transport of the target,
with the spin signs on odd labels. In addition allow any
fixed number of even gauge-singlet polynomials $O_i$ of
fixed finite patches translated to independent sites, each
with weight $a^4$. Use fixed coefficients in **unscaled**
links, their inverses and original gluinos. Sum all arguments
against the given joint test $\Phi$.

Keep [the joint equation subtraction (3)](wilson_critical_products_dec21.md).
Expand the contacts in equation-first order as in
[ordered tensors (3)](wilson_equation_current_tensor_dec23.md).
For a term with more than $k$ available slots, choose $k$
partner columns $j_1<\cdots<j_k$ in the ordered nonequation
word. Use the minor of the $C^{-1}$ contacts with sign
$$
       (-1)^{k(k-1)/2}
       (-1)^{\sum_{\substack{1\le i\le k\\
                          \text{ordered partner columns}}}(j_i-i)}
$$
and leave the omitted slots in their original undivided
Berezin integral. This is [readings (2)](wilson_spacetime_readings_dec22.md)
with no odd slot in front of the equations. In particular
it applies at every zero of the fine Pfaffian.

## 2. One test prescription

Use $H_0=\lceil\beta^6\rceil$ in fine steps in this note.
An allowed pair consists of an explicit clover at $u$ and
an ordinary gluino at $v$ in the same cell at tree distance
at most $H_0$. As in [the Taylor rule (2)–(3)](wilson_spacetime_pairs_dec22.md)
use
$$
   P_{uv}\Phi=
   \left[\Phi+a(u-v)\cdot\partial_{X_u}\Phi\right]_{X_u=X_v},
   \qquad X_v=av .                                                   \tag{2}
$$
Take the sum over all disjoint allowed pairs with coefficient
$(-1)$ per pair, including the empty set. Products on disjoint
pairs commute. Differentiate the original independent test
arguments before evaluating any of the contacts.

For a breaking only, allow also the following triple.
One equation at $v$ must hit a gluino slot of $B(x)$ in the
exact minor. Pair this equation with one explicit clover at
$u$ in the same cell as $v$ at tree distance at most $H_0$.
Use $-P_{uv}$, leaving $x$ unchanged. Regard the triple as
using the breaking, the equation and the clover, so at most
one triple occurs. Include all ordinary pairs disjoint from
it with their previous signs. A current allows no such triple.
Denote the resulting three densities by $H$, $H_S$, $H_B$.
Denote by $H_{\rm contact}$ the sum **removed** from the
breaking by the triple operation, including the alternating
signs on all disjoint ordinary pairs. Thus the breaking
with just the ordinary pairs is $H_B+H_{\rm contact}$.

This is a prescription for local collisions of the transported
probes. For example one can first take the contact of the
chosen equation with a slot of $B$ by the actual left derivative
and then use the ordinary minor identity on the remaining
slots. Laplace expansion gives precisely the same signed
sum, including the multiplicity if two equations meet the
same cubic. The relative path in (2) is supported inside
$H_0$ steps of $v$ and $|x-v|\le1$ for a triple. The common
outside transport on the paired indices is unchanged. The
physical diameter of the local part tends to zero. The test
in a triple is evaluated on $X_u=X_v$ even when the breaking
slot is a neighbor of $x$. No field is displaced and there
is no diagonal fitted to a measured value. There is **no**
clover–clover subtraction, no subtraction on an equation
meeting $S_\nu$, and no removal of a two-hit color scalar.
All tests away from the indicated diagonals are unchanged.

## 3. The limiting distributions

For $H$ use $\mathcal J$ of [the six-plane rule (1)–(2)](wilson_magnetic_cells_dec23.md).
In particular $k=l$ and $n$ even are necessary. Keep the
full equation-first determinant sign, $C^{-1}$ times the
inverse adjoint metric on each mixed pair, and the inverse
adjoint metric times $K_1(p,q)$ on every clover pair.
Use one Lebesgue four-volume per pair after identifying its
two test arguments. Independently for each $O_i$, integrate
its argument with a four-volume and multiply by its free
Wilson Wick value at the **actual** mass $m$ and identity
links in [local words §2](wilson_equation_current_words_dec23.md),
blob **1d769016552aa89c26f42ae65c4bade538f2a84c**.
Thus if using varying masses one first has an asymptotic
formula depending on $m$. The limiting version uses any
common mass limit, including $m\to0$.

For $H_S$ use $\mathcal J_S$ of
[current limit §1](wilson_equation_current_limit_dec23.md)
with $c=1,r=0$ and the same patch factors. It requires
$k=l+1$ and $n$ odd. Each determinant term contracts the
current gluino with its equation at the current site and
keeps the resulting clover, with its full spin matrix
$\gamma^{\rho\sigma}\gamma_\nu$ on each increasing plane
$\rho\sigma$. Pair this clover with the explicit ones
in exactly the same rule. In particular at $k=n=1,l=0$,
without patches, and with the notation of
[the pole (1)](wilson_joint_current_pole_dec23.md), one gets
$$
 C_{\delta\alpha}\mathcal J^{i\alpha,\gamma,j}_{S,p}
   =\delta^{ij}(\gamma^{\rho\sigma}\gamma_\nu)^\gamma{}_\delta
       K_1(p,p)\int_{\mathbb R^4}\Phi(X,X,X)\,d^4X,\quad p=\rho\sigma.
                                                                    \tag{3}
$$
This tensor is nonzero. In the breaking at $k=l+3$ use
$\mathcal J_B$ of current limit §1 with $c=0,r=1$ and
the same patch factors. It keeps the $\mu=0$ triple there.
Use zero for $\mathcal J_B$ at other $k$.

For $d$ summed labels let $M=8d+2$. Then
$$
 \boxed{\begin{aligned}
 \mathcal A_s(H-\mathcal J)+\mathcal A_s(H_S-\mathcal J_S)
    +\mathcal A_s(g^{-1}H_B-\mathcal J_B)
           &\le o(1)\|\Phi\|_{C^M},\\
 \mathcal A_s(H_B)&\le
          C(g+a^{1/2}\beta^D)\|\Phi\|_{C^M}.
 \end{aligned}}                                                     \tag{4}
$$
The same estimates hold for the three ratios by
$H_\emptyset$. In (4) the constants may depend on the orders,
patches, support, $s$ and $B_0$, uniformly on the domains
of the target. For the no-front $H$ the first estimate
also holds with **no** Taylor operations. For $H_S$ at
$k=l+1$ and $H_B$ at $k=l+3$, without patches the
corresponding raw limits already hold by current limit §1.

In particular $H_B=o(g)$ when $k\ne l+3$ in this
prescription. In the one-surplus case the sharper bound is
$$
  k=l+1:\qquad \boxed{\displaystyle
     \mathcal A_s(H_B)+\mathcal A_s(H_B/H_\emptyset)
                  \le C a\beta^D\|\Phi\|_{C^M}.}                    \tag{5}
$$
This holds with all the patches and any $n$. When $n=0$
there are no Taylor operations of either type, so (5)
uses only the original equation–equation subtraction.
There is no raw bound (5) for unrestricted $n$ by the pole (2).

[The counting argument](wilson_joint_current_count_dec23.md)
proves (4)–(5). [The Ward identity and restrictions](wilson_joint_current_ward_dec23.md)
give its action on general joint tests. In particular a single
current survives on an equation contact without requiring a
change to the six-plane covariance. This is an assertion about
the specified physical probes and products. Their contact
limits alone cannot determine the normalization of a current
on interacting local fields.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
