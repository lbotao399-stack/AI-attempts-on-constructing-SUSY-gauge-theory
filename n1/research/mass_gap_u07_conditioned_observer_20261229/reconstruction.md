# Removing measured low directions from the two-height array

Keep [Heights](heights.md), with $S_0=\|X\|\|Y\|$,
$V(M)=\sum_{i,j}|\langle E_i X,M E_j Y\rangle|$.
The target is an absolute sum, with both labels resolved
**after** inserting the matrices below. Thus pass through
a noncommuting observation inside the matrix, with the
original fine projections always at its two ends.

## 1. A general reconstruction

Let $H$ commute with every $E_i$ and suppose $H,1-H$
are contractions. The main application has $H$ the original
whole upper cut. Take an additional uncut paired roster $W$,
an arbitrary matrix $Z$ back from its output, and put

$$
       B=1-H,\quad A=ZW B,\quad P=B-A .
$$

Require just $\|P\|\le1$ on the residual. We give an automatic
choice below. There is no assumption that $P$ commutes with
$K,K_I$ or the whole heights. Use common bounds for both
$K'=K,K^\dagger$ and every positive old tag $I$,

$$
 \begin{array}{ll}
    \|H K'\|\le u,&\|H K' U_I^\dagger\|\le V_0,\\
    \|W H K'\|_{\rm HS}\le L_0,&
                \|W H K' U_I^\dagger\|\le M_0 .
 \end{array}                                                       \tag{1}
$$

Write $\zeta\ge\|Z\|$, $u'=u+\zeta L_0$,
$V'=V_0+\zeta M_0$. Then the exact measure of displacement
$v_I=V(K_I-P K_I P^\dagger)$ satisfies

$$
 \begin{aligned}
 m\sum_{|I|\in b}p_I v_I^2
 \le 12 S_0^2 \left[
   (u')^2 m F_b+2(V')^2 l F_{\bar b}
          +2\zeta^2 \sum_{|I|\in b}\sum_j p_{I,j}\right].           \tag{2}
 \end{aligned}
$$

Here $p_{I,j}$ is the original complete coefficient after
appending the $j$th new pair, with the same $p_m$ in its
normalization, as in [Pairs §2](pairs.md). The sum over new
lines uses only one new pair at a time.

To prove (2) write $L=K_I$. Use the exact identity

$$
 L-P L P^\dagger= H L + B L H^\dagger
                           + A L B^\dagger + P L A^\dagger .       \tag{3}
$$

The first two terms have joint variation at most
$2 S_0(u+V_0\|A_I\|_{\rm HS})$, by splitting at $K$
as in Heights §3, and using $B$ as a height-preserving
contraction. For the third term,

$$
        A L B^\dagger =
          Z(W L) B^\dagger-Z(W H L) B^\dagger .
$$

Use the Hilbert–Schmidt estimate in Heights (1) on both
terms. The second factor there satisfies
$\|W H L\|_{\rm HS}\le L_0+M_0\|A_I\|_{\rm HS}$ by the
same splitting. For the last term of (3) take adjoints.
$P^\dagger$ on the right is merely contractive and
$\|W L^\dagger\|_{\rm HS}=\|W L\|_{\rm HS}$. The adjoint
response has the same Hilbert–Schmidt norm by Pairs §2.
Thus

$$
 v_I\le2S_0\big(u'+V'\|A_I\|_{\rm HS}
                         +\zeta\|W K_I\|_{\rm HS}\big).
$$

Square with the factor three. Use both identities of Pairs
(3) and the parity count in Pairs §3. This proves (2),
including zero weights. See [Four](Four.lean),
[Filtered](Filtered.lean), [Refined](Refined.lean),
[Gains](Gains.lean) and [Common](Common.lean).
[ViewLaw](ViewLaw.lean) integrates (2) under common
bounds on $S_0,u',V',\zeta$ and allows a further
tag-dependent multiplier in the resulting first moment.

## 2. Why the full size of $W$ can be omitted

One choice $L_0=u\|W\|_{\rm HS}$,
$M_0=V_0\|W\|_{\rm HS}$ gives
[Prices](Prices.lean). This loses the sharp physical power
when a high, unused part of $W$ has large norm.
For $H$ commuting with both $K,K^\dagger$, take **any**
comparison matrix $S$ for $W$. Put

$$
  \epsilon_W=\|(W-S)K\|_{\rm HS},\qquad
  L_0=\|S\|_{\rm HS}u+\epsilon_W,\qquad
  M_0=\|S\| V_0+\epsilon_W R,                                    \tag{4}
$$

where $R\ge\sup_I\|U_I\|$. Indeed
$WHK'=SHK'+(W-S)K'H$.
Normality of $K$ gives the same error with $K^\dagger$.
Estimate the first term directly and use the error norm
before multiplying by $U_I^\dagger$. This proves (1).
[Amplitude](Amplitude.lean) and [FinalView](FinalView.lean)
give the bound for the native projections with the old-row
comparison of Heights (6) as well. In (3) and in the
new-pair weights it is still $W$ itself that occurs.
For example a component on the fine unit space can be
arbitrarily large without affecting (4) for this cut.

## 3. A rank-independent choice for the true upper cut

Take $u>0$, $H=\sum_{u c_i\ge1}E_i$,
$B=1-H$, and pick any gain $g\ge0$. Set

$$
       D_0=g W B,\quad R_0=(1+D_0^\dagger D_0)^{-1},\quad
       Z=g R_0 D_0^\dagger,\quad P=B-Z W B .
$$

The inverse is positive definite on the full space.
This construction is measurable even at a change of rank.
One has

$$
 \begin{aligned}
    P&=R_0-H=R_0 B=B R_0=P^\dagger,\qquad HP=PH=0,\\
    \|P\|&\le1,\qquad \|Z\|\le g/2,\qquad g\|W P\|\le1/2.           \tag{5}
 \end{aligned}
$$

Indeed $D_0 H=0$ gives $R_0 H=H$ and
$Z W B=1-R_0$. If $y=R_0 x$, then
$\|y\|^2+\|D_0 y\|^2=\operatorname{Re}\langle y,x\rangle
\le\|y\|\|x\|$. Thus $\|y\|\le\|x\|$ and by completing the
square $2\|D_0 y\|\le\|x\|$. This gives the last two
inequalities by adjunction and $D_0 R_0=g W P$.
See [Ridge](Ridge.lean), [SmoothView](SmoothView.lean),
[LowView](LowView.lean) and [Window](Window.lean).
[Recovery](Recovery.lean) supplies the inputs to ViewLaw
with $\zeta=g/2$. The factor $1/2$ occurs exactly when
a singular value of $g W B$ equals one on the tested
direction. The [rational tests](check_exact.py) include
equality, dependent rows and gains through $10^8$.

On the low space $P$ has eigenvalue
$(1+g^2\sigma^2)^{-1}$ at singular value $\sigma$ of
$W B$. It fixes every vector in $\operatorname{ran} B\cap\ker W$.
A distinct option for a sharp split is to take $Z$ equal to
the inverse on singular values at least $\tau>0$, zero on
the other singular values, with the standard polar orientation.
Then $\|Z\|\le1/\tau$, $ZW B$ is the orthogonal projection
on the corresponding right singular directions, and $P$
is the complementary projection inside the low space.
The general bound (2) applies to both choices.

## 4. Iteration at the same gain

A further written consequence of (5) uses the same uncut
$W$ and true cut $H$. For any integer $k\ge1$ take
$Z_k=(1+P+\cdots+P^{k-1})Z$. Its residual is exactly $P^k$,
since $P B=P$ and $ZW B=B-P$. The norm increases by at
most a square-root factor. In fact

$$
 Z Z^\dagger=g^2(P-P^2),\qquad
 \|Z_k\|\le g\sqrt k .
$$

To see the first equality expand
$Z Z^\dagger=g^2 R_0 D_0^\dagger D_0 R_0$ and use
$R_0^2=H+P^2$. For the second, on any vector $x$,

$$
 \begin{aligned}
 \|Z_k^\dagger x\|^2
 &\le k\sum_{j=0}^{k-1}\|Z^\dagger P^j x\|^2\\
 &= k g^2\sum_{j=0}^{k-1}
               \langle x,(P^{2j+1}-P^{2j+2})x\rangle
 \le k g^2\|x\|^2 .
 \end{aligned}
$$

The last inequality uses $0\le P\le1$ by its displayed
spectrum, and sums the indicated subset of the nonnegative
successive decreases through $2k$. Thus the absolute estimate
(2) also holds outside $P^k K_I P^k$, with
$\zeta=g\sqrt{k}$. On every direction with $g\sigma\ge1$
the residual operator now has norm at most $2^{-k}$.
This does not improve its value on the null space.
The remaining term is a two-sided compression at the
**original** heights, with no commutation of $P$ through
either endpoint.
