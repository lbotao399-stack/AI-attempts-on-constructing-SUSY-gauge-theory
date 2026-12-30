# Forgetting endpoint labels before taking the norm

Fix the list of $k$ arguments in [Expansion](expansion.md).
Let $I$ index its positions. Work on a single draw. For a
joint test $g$ write $g_T$ for its evaluation with coordinates
outside $T$ set to zero. An anchor can also be supplied as an
extra symbol when height zero is absent. Define

$$
      \Delta_S g=\sum_{T\subseteq S}(-1)^{|S|-|T|} g_T .
$$

Here we analyze the signed response to $g$, in distinction
to the absolute sum $V(g)$ of the [statement](README.md).
Use the full norm for the response, or follow it by one
common bounded reading. The claim needs no differentiability
of $g$ and no convergence of its values as the draw varies.

## 1. A class of tests at the joint origin

Assume the following bounds, with $h_i=\min(1,c_i/r)$,
a uniform $C$ and $g_\varnothing$ bounded.

$$
 \begin{aligned}
 |\Delta_{\{i\}}g|&\le C h_i,\\
 |\Delta_S g|&\le C\sum_{i\in S}\prod_{j\in S\setminus\{i\}} h_j
                                   &&(|S|\ge2).                  \tag{1}
 \end{aligned}
$$

For example, any product of functions, each bounded and
Lipschitz at zero at its own scaled argument, works. So does
$|h_i-h_j|\prod_{\ell\notin\{i,j\}}(1+h_\ell)$.
For the latter test take differences first on the two distinguished
positions. A difference on both gives $-2\min(h_i,h_j)$, one
gives the one variable, and no difference gives zero when
both are anchored. Differences in the remaining coordinates
supply exactly their $h_\ell$. Equal small heights on the two
distinguished positions preclude an estimate by their product.
Finite sums and bounded measurable coefficients common to
the evaluations in a difference are allowed.

For $k=2$ it suffices that
$|g(c,d)-g(0,0)|\le C\max(h(c),h(d))$ on both axes and
on the joint arguments. Use the triangle inequality to get
(1). Even the absolute sum with weight $|g-g(0,0)|$ satisfies
the corresponding estimate in this case, directly by
[Expansion (4)](expansion.md). For $k>2$ the weaker condition
just at the common origin is not used in place of (1).

## 2. The faces use the uncut *original* rows

Let $Y_S(\mathbf c_S)$ denote the sum of $Y(\mathbf c)$ over
the labels outside $S$. Multilinearity and $\sum E_c=1$
mean that precisely these omitted rows become ordinary uncut
rows. Put $Y_\varnothing=\sum_{\mathbf c}Y(\mathbf c)$.
The identities

$$
 \begin{aligned}
 \sum_{\mathbf c}g(\mathbf c)Y(\mathbf c)-g_\varnothing Y_\varnothing
      &=\sum_{\varnothing\ne S\subseteq I}
         \sum_{\mathbf c_S}\Delta_S g\,Y_S(\mathbf c_S),\\
 D&:=\left\|\sum_{\mathbf c}g(\mathbf c)Y(\mathbf c)
                         -g_\varnothing Y_\varnothing\right\|
       \le\sum_{\varnothing\ne S\subseteq I}
        \sum_{\mathbf c_S}|\Delta_S g|\,\|Y_S(\mathbf c_S)\|
                                                                    \tag{2}
 \end{aligned}
$$

follow by collecting the coefficient of each $g_T$ in
$\sum_S\Delta_Sg$. It vanishes unless $T=I$, when it is one.
The second line is a norm bound after summing each forgotten
coordinate, so it does not require an absolute sum over the
forgotten labels. See [Difference](Difference.lean),
[Marginal](Marginal.lean) and [Recovery](Recovery.lean).

For the retained-row case, move the omitted positions next to
the uncut spectator list by the original permutation. Their
signs are determined by the position order. If a forgotten
argument is a row of $B$, evaluation on it amounts to
exterior contraction on the output. A repeated index gives
zero, and reordering the output contributes the exterior sign.
A bounded finite combination gives the corresponding sum
of contractions of operator norm bounded by its coefficient
norm. Thus with all the omitted rows fixed, the map on the
exterior vector for $S$ costs at most a fixed constant. This
also works for lower readings through the prescribed bounded
substitutions. Only the positions in $S$ are now compared
with the shorter rows. A term with any elementary measured
ordinary argument can instead be bounded as an error on the
whole assignment by [Transfer §2](transfer.md), replacing
that argument with zero.

## 3. Cost of the difference

Apply [Expansion (4)–(6)](expansion.md) to the list indexed
by $S$ on this draw. The singleton in (1) pays $At$. On a
larger face each of the $|S|$ products leaves one designated
argument free. Pay
$|S|! A^{|S|}t^{\lfloor |S|/2\rfloor}$ per product.
All these factors contain at least one $t$.
Let $W$ bound the sum of these costs on each one face,
including its constants. On a good draw use $A\ge1$ as in
[Transfer §1](transfer.md). Then $W\le C_k A^k t$ for
$k\ge1$. One may take $W=0$ if $k=0$.

Let $L$ be the sum of the absolute comparison errors in (2),
including the multiplier bounds. On a discarded draw the
entire bound on the right in (2) can be assigned to $L$.
For $T_0=2D_0R^2 O$ of Expansion, the inequalities are

$$
 \begin{aligned}
 D &\le 2^k W (N_*+\sqrt{N_*T_0/m})+L,\\
 m\,\max(D-L,0)^2/N_*&\le
                 2(2^k W)^2 (mN_*+T_0).                         \tag{3}
 \end{aligned}
$$

[Face](Face.lean) allows a separate comparison, target space,
ordering and error at every face. Its cost already includes
the multiplier and reading budgets. [Transfer](Transfer.lean)
proves (3). [Original](Original.lean) and
[Conclusion](Conclusion.lean) pass the scalar inequality to
an integral, with a common upper bound on the budget.
Only the scalar quantities used in that integral require
measurability. On discarded draws one can use an empty
sum of comparison tests and the direct error. By
[Transfer §§2–4](transfer.md) this gives

$$
   \int |z|^2 D^2/N_*\,d\pi_m \le t^2 x^{o(1)},\qquad
   \int_E |z|D\,d\pi_m\le t\,x^{o(1)}\sqrt{\nu_m(E)} .
$$

The estimate is for the difference from the actual constant
test including its entire uncut coefficient. A bound on
the difference alone says nothing about the limiting value
of that coefficient.
