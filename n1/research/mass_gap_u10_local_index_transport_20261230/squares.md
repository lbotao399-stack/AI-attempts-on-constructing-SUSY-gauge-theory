# The localized affine subtraction and its Gaussian moment

The computation in this file is on **one** original
component conditional on its actual tags, frozen links
and output data. Its inputs are [the six rows](weighted.md).
We keep the original coordinates of November §10.4.

To avoid confusion with the block ratio, write $B$ for
$LP$, where $P$ restricts to the true active columns.
Put $A=B^*B+I-P$, $j_0=B^*f$ and $u=B\bar a+f$.
The vector $f$ includes **all** the frozen inputs with
the extension of (10.16). Keep a selected row in full,
even if its linear active coefficients happen to vanish.
Each selected row includes the square root of its channel
weight. The notation $P_\alpha(a)$ from (31) includes
that convention. We use only active random coordinates,
extending by zero as necessary.

## 1. What to keep together

The component contains exactly once the terms
$-\beta(E_\alpha-P_\alpha(a))$ of the retained rows,
and $-\beta P_\alpha(\bar a)$ at those row anchors
from (11.2). This is the required product rule in
November §11.1(1), extended to an ordinary box by
[Component](component.md). It is essential to retain
the mean term also on that box.

Set $w_\alpha=0$ on other anchors, and write
$d_\alpha=1-\gamma w_\alpha$ with
$\gamma=\lambda/\beta$ as before. Add
$\lambda q_f(w)$ to the exponent. By (29) and
$q_n(w)\ge0$ it is bounded above by

$$
 \begin{aligned}
 &\lambda q_c(w)+\lambda |e|\\
 &\quad-\beta\sum_\alpha d_\alpha
       [E_\alpha-P_\alpha(a)+P_\alpha(\bar a)]\\
 &\quad+\lambda\sum_\alpha w_\alpha
                 [P_\alpha(a)-P_\alpha(\bar a)] .
 \end{aligned}\tag{32}
$$

All sums of retained rows in (32) include the entire
joined required products. Only rows meeting the nonzero
weight enter the last sum. By (31) the middle line
pays the two large-input costs and still leaves the
original form of rare gain with a positive reduced
constant. The term involving $d_\alpha P_\alpha(\bar a)$
can be discarded after this regrouping.

## 2. A small cross term on the physical box

Let $W$ be the diagonal row weight and $W_a$ its
sampling on the active links. With $a=\bar a+gZ$,
the last sum before multiplication by $\lambda$ is

$$
 \tfrac12g^2\|W^{1/2}BZ\|^2
   +g\langle Z,B^* W u\rangle .                            \tag{33}
$$

Use $B^*u=A\bar a+j_0$ on the active coordinates.
In particular, the **constant at a frozen boundary**
is accounted for in this normal equation. We have

$$
 B^* W u=W_a(A\bar a+j_0)+(B^* W-W_aB^*)u .
$$

The first term has sup norm at most
$C_L t e^{-c_L r}$ by (10.20). In the second term,
$\|u\|_\infty\le C_L t$ by (10.8), (10.15)–(10.17)
and (10.20), including the frozen cutoff and the true
good copied-field stencils. The column sum bound on
$B$ and the maximum change in weight across its stencil
give a sup bound $C_L t(1+r)/D$.
Outside the input buffer both terms vanish. Wherever
the second term of (33) is evaluated we have
$|gZ_i|\le C_L t$. This follows from the retained
regular charts on the box and $\|\bar a\|_\infty\le C_L t$.
If a term outside the weighted stencil was introduced
only to show cancellation in the normal equation, use
the bound on the resulting vector on the actual
columns of $B^*W$. The other columns do not contribute.
Thus the cross term costs at most

$$
 C_L M_0 t^2\left((1+r)/D+e^{-c_L r}\right).                \tag{34}
$$

There is no bound by a fixed multiple of
$\sum_\alpha P_\alpha(\bar a)$ with a constant larger
than its available coefficient. Such a loss would be
serious on a box with $M_0 t^2\gg1$.

## 3. The original marginal

For a regular or a flagged component with a nonzero
output predicate, use the completion in the proof of
November Lemma 11.1, p. 147. Complete the output by
its actual flags, without adding any fine or noise
seeds. Complete the frozen data and tags arbitrarily
off the recorded reads. The estimates of §10.4 allow
formal fine and noise membership and arbitrary frozen
values. The completion serves to bound the matrix,
without changing any factor in the component.
Every column on which $W^{1/2}B$ depends is in the
used coordinate set $I$. The actual covariance on it
is the **principal submatrix** $C[I,I]$. Thus

$$
 W^{1/2} B_{[:,I]} C[I,I] B_{[:,I]}^* W^{1/2}
      = W^{1/2} B C B^* W^{1/2}.                             \tag{35}
$$

Here the two sides include the same zero rows if
necessary. Use $C=A^{-1}+O_L(e^{-c_L r})$ in operator
norm from (10.19)–(10.23). Since $B^*B\le A$ and
$0\le W\le I$, the right side has norm at most
$1+C_L e^{-c_L r}$. Its rank is at most $C_L M_0$.
This uses no estimate on the number of **other**
coordinates or their distance from the box.

In the normalization of (11.2) one has $g^2=1/\beta$.
If $g$ is the comparison length in [Components §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_occupied_components_dec24.md),
the covariance of $Z$ at the real coupling is instead
$C[I,I]/(\beta g^2)$. In both cases the covariance
of $\sqrt{\beta}\,g W^{1/2}BZ$ is (35).
Take $p=32$, $q=32/31$. For $\gamma\le15/16$,

$$
 q\gamma\|W^{1/2}BCB^*W^{1/2}\|
       \le (30/31)(1+C_L e^{-c_L r})\le 61/62
$$

after delay. Diagonalize the real covariance and
integrate the independent normal squares. For their
eigenvalues $\sigma_i$ the result is

$$
 \left\|\exp\!\big(\tfrac{\lambda g^2}{2}
               \|W^{1/2}BZ\|^2\big)\right\|_{L^q}
  =\prod_{\sigma_i>0}(1-q\gamma\sigma_i)^{-1/(2q)}
  \le\exp(C_L M_0).                                        \tag{36}
$$

The real proof applies also with the old mass names
in their absolute coefficient norm. They do not change
the gauge coupling. No complex Gaussian tilt is used.

## 4. Combined cost

Use Hölder once with (36). The other factor uses the
original component majorants in $L^{32}$, detailed in
[Component](component.md). The power $q$ is absent
from the outgoing exponential in (32). We have
carried the **same $\lambda$** on a physically fixed
taper sampled at the coarse sites. In addition to the
ordinary count and cover costs, the logarithmic cost
from (29), (31), (34), truncations and (36) is at most

$$
 C_L M_0\left[1+
    \beta\left\{t^2\frac{1+r}{D}
                   +(1+r)^2 t^3+t e^{-c_L r}\right\}\right].
                                                               \tag{37}
$$

The calculation is valid wherever every protected
profile required in the proof holds. For a term in
which one of those profiles was differentiated, its
nonzero derivative enforces the same support bounds.
In particular (36) is used after returning to the
original $Z$ variables. Differentiating the displayed
upper bound in place of the coefficient would not
justify a derivative estimate.
