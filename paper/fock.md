# From the occupied vector to every gluino insertion

[November §§116–118, pp. 932–942](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=932) · [Gluino integral](sources.md) · [Exact examples](check_fock.py)

[The proof in Lean](occupied.md) starts from the raw field and uses right
Grassmann derivatives. The calculation below starts from the doubled
field and integrates out the auxiliary pairs.

The occupied **vector** has norm one for real adjoint matter. Its matrix
element against the reference state can be zero. The distinction matters
when an insertion fills a zero mode.

## Which pairing?

At a fixed regular gauge field let $P$ be the positive spectral projection
of the [Hermitian Wilson kernel](regulator.md) $H_W$ and $P_\pm$ the two
spin projections of $\gamma_5$. The article's charge conjugation matrix
is $C$. The pairing in the creation exponential (116.10) is instead
[`realForm`](../formal/overlay/Paper/Symmetry.lean). In the source notation
it acts on spin by

$$
J_{\rm spin}=C\gamma_5=\operatorname{diag}(J,J),\qquad
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$

It acts as the identity on sites and colors in the tensor product.
The real adjoint links and seam signs, and the four identities
$\gamma_\mu J_{\rm spin}=J_{\rm spin}\bar\gamma_\mu$, give

$$
H_W J_{\rm spin}=J_{\rm spin}\bar H_W,\quad
P J_{\rm spin}=J_{\rm spin}\bar P,\quad
D=\gamma_5(P-P_-),\quad CD=J_{\rm spin}(P-P_-).
$$

The second identity follows by applying the first to the eigenvectors.
In (117.5) both off-diagonal blocks vanish. The compressed matrix on
the full space is $J_{\rm spin}$ itself, with inverse $-J_{\rm spin}$.
No slowly varying color frame enters this specialization.

Write $r=\operatorname{rank}P$. In its range, start with a unit vector $v$.
Its partner $-J_{\rm spin}\bar v$ is orthogonal to it by skew symmetry,
and has norm one. The antilinear isometry $v\mapsto J_{\rm spin}\bar v$
squares to $-1$, hence preserves the pair and its orthogonal complement.
Iteration gives $r$ even and an orthonormal frame $W$ in which
$W^\dagger J_{\rm spin}\bar W$ consists of blocks $J$.

In Fock space $a_i^\dagger$ means left exterior multiplication by basis
vector $i$, and $a_i$ is its adjoint, left contraction. For a skew matrix
$A$ let $\mathcal P(A)$ be (116.10), the exponential of
$(a^\dagger)^T A a^\dagger/2$ acting on the empty wedge.
The degree-$r$ term of $\mathcal P(PJ_{\rm spin})$ is exactly the
projection of $\mathcal P(J_{\rm spin})$ onto the occupied line. Indeed
$PJ_{\rm spin}P^T=PJ_{\rm spin}$. In any orthonormal occupied frame
with columns $w_i$, (117.7) gives

$$
v_P=\operatorname{Pf}(W^\dagger J_{\rm spin}\bar W)
             \,w_1\wedge\cdots\wedge w_r,\qquad \|v_P\|=1 .
$$

The norm follows by using the paired frame. Under $W\mapsto WV$
the Pfaffian acquires $\overline{\det V}$ and the wedge acquires
$\det V$. Their product is one. The overbar in the line following
(117.7), p. 937, is essential. At $r=0$ the vector is the empty wedge.

For the derivative at any one link, project the frame at the initial
field by the moving $P$ and multiply on the right by the inverse square
root of its Gram matrix. At the initial point $P\dot P P=0$, so the
Gram derivative vanishes and $\dot W=\dot P W$. In (117.16),

$$
\frac{d}{dt}(W^\dagger J_{\rm spin}\bar W)
 =W^\dagger(\dot P J_{\rm spin}+J_{\rm spin}\dot{\bar P})\bar W
 =2W^\dagger P\dot P P J_{\rm spin}\bar W=0
$$

at that point. On each occupied vector $[\dot P,P]W=\dot P W$.
Writing $d\Gamma$ for the sum of one-particle actions in the wedge
slots, (117.15) reduces to
$\dot v_P=d\Gamma([\dot P,P])v_P$ with scalar term zero.
The weighted estimate for this commutator follows from the
[projection and product bounds](locality.md). This computation uses
the real representation. It does not remove the SU(5) phase.

## The ordered identity

Order the spin pairs with the positive pairs first, in the natural
order inside each pair. Put $p=\operatorname{rank}P_+$ and
$m=\operatorname{rank}P_-/2$. The corresponding filled positive wedge
is $\Omega_+$ in (116.11), since its Pfaffian is one. For
$\xi=\sigma-\lambda$ let $[\lambda,\xi]_{\rm top}$ extract the
coefficient of all $\lambda$ followed by all $\xi$ in this order.
The fixed reference coefficient at $D=1$ equals
$\operatorname{Pf}(C)\operatorname{Pf}(-C)$.
For each spin pair labelled $1,2$ the two components of the operator
column $X$ are

| Spin | $X_1$ | $X_2$ |
|---|---|---|
| positive | $a_2^\dagger$ | $-a_1^\dagger$ |
| negative | $a_1$ | $a_2$ |

For **every ordered polynomial** $O$ the [fiber](../formal/overlay/Paper/Block.lean)
divided by its fixed reference coefficient satisfies

$$
\boxed{
\frac{[\lambda,\xi]_{\rm top}
 \left(e^{\lambda^TCD\lambda/2-\xi^TC\xi/2}O(\lambda+\xi)\right)}
 {\operatorname{Pf}(C)\operatorname{Pf}(-C)}
 =\langle\Omega_+,O(X)v_P\rangle .}
$$

A change to the code's top order changes numerator and reference by
the same sign. For $O=1$ this is $\operatorname{Pf}(CD)/\operatorname{Pf}(C)$.
The lower half in the table uses the **observable** annihilator of
p. 942. The source's microscopic lower Grassmann variable represents
its negative. Expressing a word in those source variables contributes
$(-1)^t$ to its coefficient for $t$ lower letters.

### 1. Which degree can survive?

The letters in $X$ anticommute, since positive and negative spin
spaces are orthogonal. Repeated indices give zero on both sides.
It suffices to take an increasing word with $s$ positive letters
followed by $t$ negative letters. The right side needs $r+s-t=p$.

On the left, in $(\sigma,\lambda)$ coordinates the infinitesimal
substitution is
$\delta\sigma=\gamma_5\sigma$,
$\delta\lambda=\gamma_5(\sigma-D\lambda)$.
The variation of the exponent vanishes by
$D^TC=CD$ and $\gamma_5D+D\gamma_5=2D\gamma_5D$.
The trace of the substitution is

$$
\nu=\operatorname{Tr}\gamma_5(1-D)
   =\operatorname{Tr}(P_+-P)=p-r .
$$

On a top coefficient the infinitesimal substitution acts by this
trace, and on the inserted word it acts by $s-t$. This proves the
same condition on the left. See
[`insertion_index`](../formal/overlay/Paper/FixedIndex.lean).
This step requires no multiple-of-four assumption.

### 2. Integrate the auxiliary pairs

Split the physical weight into the exponentials of $J_{\rm spin}P$
and $-J_{\rm spin}P_-$. Divide the $\xi$ integral by its fixed
coefficient $\operatorname{Pf}(-C)$. Each auxiliary pair has even
degree, so integrating it introduces no cross sign. In the following
table include the second physical exponential, and write the two
physical generators in a pair as $\lambda^1,\lambda^2$.

| Inserted components of $\sigma$ | none | first | second | both |
|---|---|---|---|---|
| positive pair | $1$ | $\lambda^1$ | $\lambda^2$ | $\lambda^1\lambda^2-1$ |
| negative pair | $1-\lambda^1\lambda^2$ | $\lambda^1$ | $\lambda^2$ | $1$ |

For the last entry,
$(1-\lambda^1\lambda^2)(\lambda^1\lambda^2+1)=1$.
Thus the table contributes degree at most $s+2m-t$.
The remaining weight has degree at most $r$ by its rank.
When $r+s-t=p$, the sum of these maxima equals $p+2m$.
Only the highest term in each entry can contribute.

### 3. Read the Fock matrix element

Change variables by $\lambda=J_{\rm spin}z$, of determinant one.
The remaining skew form becomes
$J_{\rm spin}^T J_{\rm spin}P J_{\rm spin}=PJ_{\rm spin}$.
Its top occupied term is $v_P$ written in the exterior basis $z$.
Each positive selected pair contributes the indicated product of
$z^2,-z^1$.

For a negative pair the four leading terms in the table become
$-z^1z^2,z^2,-z^1,1$. These are obtained by applying, respectively,
$1,-\partial_1,-\partial_2,\partial_1\partial_2$ to $-z^1z^2$,
with $\partial_i$ the left Grassmann derivative. The product of
the $m$ initial minus signs cancels $\operatorname{Pf}(C)=(-1)^m$.
Let $\omega_-$ be the full negative wedge and $k_1,\ldots,k_t$ the
selected negative slots. Their contribution is therefore
$(-1)^t\partial_{k_1}\cdots\partial_{k_t}\omega_-$.

The top coefficient of any derivative is zero. Moving these derivatives
from $\omega_-$ to the even vector $v_P$ by the graded product rule
costs $(-1)^{t+t(t-1)/2}$ and reverses their order. Restoring order
costs $(-1)^{t(t-1)/2}$. Together these cancel $(-1)^t$.
The positive letters can be left on the far left throughout since
$v_P$ is even and no negative derivative acts on a positive slot.
Extracting the top coefficient after multiplying by $\omega_-$ now
extracts precisely the filled positive component. This proves the box.

For example a missing positive pair gives vacuum coefficient zero and
two-letter coefficient $+1$. An extra occupied negative pair gives
zero and $-1$, since $a_1a_2(z^1z^2)=-1$. For an insertion of the
physical field $\lambda$ alone, undo the
[auxiliary contact factor](sources.md#what-the-block-variable-measures).
No division by a field-dependent vacuum is involved.

## Returning to the raw field

The contact can also be undone inside the matrix element. With
$X^\dagger$ the column of component adjoints,

$$
X+C^{-1}X^\dagger=a+J_{\rm spin}a^\dagger .
$$

In fact $C^{-1}=-C$ and $J^2=-1$. The relation
$X_i\Omega_+=0$ follows since a positive creator finds a filled slot
and a negative removal finds an empty one. Thus the bra kills
$X_i^\dagger$, as in the
[erratum to the earlier words calculation](../n1/research/overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md).
In a product, move the leftmost adjoint to the bra. Its contraction
at position $j$ with an earlier $X$ at $i$ is $(C^{-1})_{ji}=C_{ij}$
with the sign for crossing the intervening letters. The contraction
in the $\xi$ average is $(C^{-1})_{ij}=-C_{ij}$. Their sum is zero.
Iteration proves the same boxed identity with the $\xi$ integral
omitted, the reference reduced to $\operatorname{Pf}(C)$ and $O$
evaluated at $a+J_{\rm spin}a^\dagger$ on the right.

The [earlier calculation, (1)–(3)](../n1/research/overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
uses $C=-J_{\rm spin}\Gamma$. Here $C=+J_{\rm spin}\gamma_5$.
For a word of length $2j$, replacing $C$ by $-C$ in a normalized
coefficient of a $2k$-slot Gaussian changes its sign by
$(-1)^{k-j}/(-1)^k=(-1)^j$. This is the factor $\mathrm i^{2j}$
in the other field convention. Keeping that factor here would give
the wrong two-letter coefficient.

## The exact finite-time integral

In [November (125.4), pp. 1008–1011](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=1008),
$\Gamma(e^{uH_W})$ acts by $e^{uH_W}$ on each wedge slot.
Take $u\ge0$. In the paired eigenbasis of $H_W$, let $h_j$ be
the eigenvalue on pair $j$ and $\omega_j$ its oriented two-vector.
All products over $j$ below count **one eigenvalue per pair**.
Then

$$
\Gamma(e^{uH_W})\mathcal P(J_{\rm spin})
=\prod_{\substack{j\\\text{eigenpairs}}}
  (1+e^{2uh_j}\omega_j).
$$

Divide by the product of the scalars $1+e^{2uh_j}$. This is a convex
combination of oriented occupied wedges. Pair $j$ is independently
included with probability $e^{2uh_j}/(1+e^{2uh_j})$. The boxed proof
applies to each subset because it uses only a Hermitian projection
intertwining $J_{\rm spin}$ with conjugation. On the Grassmann side,
changing the occupation of one pair adds to the exponent a decomposable
two-form. Its square is zero. Thus the exponential is affine separately
in each occupation and the average replaces the projection by
$(1+\tanh(uH_W))/2$. In particular the exact substitution in the box is

$$
\begin{aligned}
D_u&=\tfrac12(1+\gamma_5\tanh(uH_W)),\\
v_P&\longmapsto
\frac{\Gamma(e^{uH_W})\mathcal P(J_{\rm spin})}
{\det(1+e^{2uH_W})^{1/2}} .
\end{aligned}
$$

The square root is positive. The same substitution works for the raw
field. The [Wilson gap](regulator.md) gives the following two checks
on the physical support, with $d=\sqrt{19/25}$,

$$
\begin{aligned}
\|D_u-D\|&\le (1+e^{2ud})^{-1},\\
\gamma_5 D_u + D_u\gamma_5-2D_u\gamma_5D_u
 &=\tfrac12\gamma_5(1-\tanh^2(uH_W)),\\
\|\gamma_5 D_u + D_u\gamma_5-2D_u\gamma_5D_u\|
 &\le 2e^{-2ud}.
\end{aligned}
$$

The middle line follows by expanding the product in its indicated
order. At $u=0$ the defect is exactly $\gamma_5/2$. At finite $u$
one cannot use the Step 11 symmetry of $D$ for this auxiliary operator.

With the [mass insertion](auxiliary.md#every-coefficient-at-finite-time)
the vacuum can be computed two ways, by positive principal minors
at positive evolution time and by the Pfaffian of $C[m+(1-m)D_u]$.
Here $m$ denotes the real comparison mass, as in Step 5.

The scalar removed in the finite-time identity is

$$
\det(1+e^{2uH_W})^{1/2}
=e^{u\operatorname{Tr}(H_WP)}
 \prod_{\substack{j\\\text{eigenpairs}}}(1+e^{-2u|h_j|}).
$$

If one removes **only** the first factor as in §125.1, the coefficient
of $v_P$ is exactly one. Every missing positive or added negative
pair contributes $e^{-2u|h_j|}$. Distinct choices give orthogonal wedges.
Since there are $6N^4$ pairs,

$$
\begin{aligned}
\left\|e^{-u\operatorname{Tr}(H_WP)}
 \Gamma(e^{uH_W})\mathcal P(J_{\rm spin})-v_P\right\|^2
 &=\prod_{\substack{j\\\text{eigenpairs}}}
       (1+e^{-4u|h_j|})-1\\
 &\le \exp(6N^4 e^{-4ud})-1 .
\end{aligned}
$$

This proves convergence at fixed $N$. The bound contains the number
of modes. Moreover the leading scalar varies with the links.
[The two-boundary calculation](reflection.md) shows why it cannot
simply be divided out of the positive form. The [optimal scalar](finite-column.md)
gives the exact minimum error on all exterior matrices. The error
has a sharp transition on flat links.

[`check_fock.py`](check_fock.py) compares exterior minors and explicit
creation and removal with the doubled Grassmann polynomial on 1,104
increasing words. It includes empty and full spaces, unequal ranks,
a balanced zero, and complex mixtures of holes, particles and transverse
pairs. The tests also use a change of basis with determinant $\mathrm i$
and all eight choices of signs on three evolving eigenpairs.
