# Clustered vacuum sectors of the four-space functional

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D12, D08 and D11.
Li Botao, operator. Claude Opus 5.6 (Anthropic), 25 December 2026 UTC.
Input main **48585338**. Use
[the note on translations](overlap_antiperiodic_states_dec25.md),
blob **29703740ecaae04097e2ee4d223ae7b8436f0ae7**,
[the volume note](overlap_antiperiodic_volume_dec25.md),
blob **d0b834d5678f515f8feec873a7cf4d8c76e14f85**,
[the hierarchy note §4](overlap_antiperiodic_hierarchy_dec25.md),
blob **d952bce1348f10fc89a440d6ccea41c82a26e0b8**,
[plane (2)](overlap_gram_plane_dec25.md),
blob **c278ff8605df25b6f17d1f8dacf7f1de356e0ef6**,
[the supercurrent note](overlap_supercurrent_separated_dec25.md),
blob **c7243f773b7215c5e43a3654569860108ad099b8**,
[the products note §6](overlap_composite_products_dec25.md),
blob **cbd49ed9fdf7295ae6f73b539d1163f0c75be4c6**,
and, in §5 only, [the short-distance note](overlap_short_distance_dec25.md),
blob **d15ad761d9ce7ffdf0b246d21c0c47e56441c27b**.

The note on translations gives a Hilbert space with $H\ge0$, commuting momenta and an invariant unit
vector for the four-space functional $\omega_\infty$. It does not choose a sector. The functional may
be a mixture of several vacua. Here we split it into functionals that cluster on average, and show
what the parts keep.

The method is soft. The functionals with the symmetries, the positivity on all axes and the
chessboard bounds of $\omega_\infty$ form a compact convex set. We show that its extreme points
are exactly the functionals with clustering in the mean. By the theorem of Choquet $\omega_\infty$
is an average of extreme points. For a countable family of words almost every part has the
short-distance limit of the full functional along a subsequence of scales, so it is not trivial.
The averages at infinity of all words in the 30 marks of the note on translations are the same in
every direction, for every vector state. So a domain wall is not a vector state of any part.

The result is conditional on the packets cited and on their November inputs. Spin is antiperiodic on
all four axes. No grade is changed here.

## 1. A compact convex set of functionals

**Words.** A *mark* is $\overline O_v(f)=\sum_\alpha v_\alpha\overline O_\alpha(f)$, with the 24
currents or with the six bilinears of the note on translations, $|v|\le1$ and
$f\in C_c^5(\mathbb R^4)$. Let $\mathcal W$ be the space of separated words in these marks: finite
sums of ordered products in which the supports of the profiles are pairwise disjoint. We take
$\mathcal W$ modulo linearity in $v$ and $f$ and modulo the sign rule: exchanging two odd factors
changes the sign. Both hold for the Berezin integral. If two words have disjoint supports, their
product is in $\mathcal W$. We then call them separated.

Planes are always orthogonal to an axis, and they are oriented: one side is called the upper side.
For a plane $p$ with the upper side in the positive direction, $\Theta_p$ is the reflection of the
note on translations. It is antilinear, reverses the order of the factors as in (2) of
[plane](overlap_gram_plane_dec25.md), and acts on $v$ by a unitary matrix and conjugation. For the
opposite orientation we change the sign of $\Theta_p$ on odd words. This is the sign rule after
(1) of the volume note. By §4 of the hierarchy note $\Theta_p^2=1$, and reflections at planes of
different axes commute on even words.

**Definition.** Let $\mathcal K$ be the set of all linear functionals $\omega$ on $\mathcal W$
with these properties.

* (a) $\omega(1)=1$, and $\omega=0$ on odd words.
* (b) $\omega(T_vF)=\omega(F)$ for $v\in\mathbb R^4$.
* (c) $\omega((\Theta_pF)F)\ge0$ for each oriented plane $p$ and each $F$ with supports above $p$.
* (d) For a grid of cells of side $\ell=3^k/2$, $\ell\ge\ell_0$, with any offset, let $A_c$ be a
  product of $p_c$ marks in the cell $c$, with supports at distance at least one from the faces.
  For finitely many different cells
$$
      \Big|\omega\Big(\prod_cA_c\Big)\Big|\le\prod_c\|A_c\|_\ell,\qquad
            \|A_c\|_\ell=\kappa_\ell(p_c)\prod_{\rm marks}\|f\|_{C^4},\quad\kappa_\ell(0)=1 .   \tag{1}
$$
* (e) Let $X$ be a word and $U$ an open set, disjoint from the support of $X$, whose complement is
  compact. If $\omega_\infty(XW)=0$ for all words $W$ with supports in $U$, then $\omega(XW)=0$
  for all these $W$.

In (e) is for example the conservation of the current of the supercurrent note. Take
$X=J_\mu(\partial_\mu f)$ and for $U$ the complement of $\operatorname{supp}f$. It is not enough
that $W$ is separated from $X$: if $f=1$ on an open set and $W$ has supports there,
$\omega_\infty(XW)$ is a contact term and not zero in general. This is why $U$ appears.

**Lemma 1.** *With suitable numbers $\ell_0$ and $\kappa_\ell(p)$ the functional $\omega_\infty$
is in $\mathcal K$. The set $\mathcal K$ is convex, and compact and metrizable for pointwise
convergence on $\mathcal W$.*

*Proof.* (a) holds by parity, (b) is Theorem 1 of the note on translations, and (c) is its §3 for
the first orientation. If $F$ lies below such a plane, then $G=\Theta_pF$ lies above it, and
$(\Theta_pG)G=F\,\Theta_pF$. This is $(\Theta_pF)F$ with the sign of the opposite orientation. For
(d) take cells with faces in $(\mathbb Z+\frac12)a_0$ and a selected period $d$. The chessboard
estimate (6) of the volume note bounds the left side by a product over the cells $c$ of filled
values to the power $M^{-4}$. Its (5) with $s=0$ and $Y=1$ bounds each of them, and the cells
without a word give one. This passes to $\omega_\infty$. A grid with another offset is a
translate, so use (b). The marks $\overline O$ differ from the marks there by numbers bounded by
$C_\ell\|f\|_{C^4}$. Expand the product in each cell. This changes only $\kappa_\ell(p)$, and so
does the sum over $\alpha$.

A product of marks lies in one cell of a grid with a large side. So (1) bounds $\omega(F)$ for
each $F$ uniformly on $\mathcal K$. It also shows that $\omega$ is continuous in the profiles in
the $C^4$ norm, for supports in given disjoint compact sets. So $\omega$ is determined by its
values on countably many products. The conditions (a)–(e) are linear equations and closed
inequalities. $\square$

**The Hilbert spaces.** Let $\omega\in\mathcal K$ and let $p$ be an oriented plane. On words $F,G$
above $p$ put $\langle F,G\rangle_p=\omega((\Theta_pF)G)$. The proof of Theorem 2 of the note on
translations uses only (b), (c), the continuity and a bound of $\omega((\Theta_pF)T_\tau F)$
uniform in $\tau$, which follows from (1). So there are a Hilbert space, a generator $H\ge0$ of
the shift away from $p$, commuting momenta $\mathbf P$ along $p$, and the invariant unit vector
$\Omega$. By (b) they depend only on the direction, one of the eight directions $\pm x_\mu$. Write
$[F]_p$ for the class of $F$.

**A uniform bound.** For a word $W$ let $\|W\|_*^2$ be the supremum of $|\omega((\Theta_pW)W)|$
over all planes $p$ that do not meet the convex hull of its support. Let $W$ be a product of $N$
given words, each shifted by an arbitrary vector, with disjoint supports. If $w$ bounds the widths
of the given words, and $\ell>2N(w+2)$, one can choose for each axis an offset such that the faces
have distance at least one from the supports of the $N$ words and their images under $\Theta_p$.
By (1)
$$
                      \|W\|_*\le C_N ,                                                      \tag{2}
$$
and $C_N$ does not depend on the shifts. This also holds for averages over the shifts.

## 2. Averages over boxes

Let $\Gamma$ be $\mathbb R^4$ or $\ell\mathbb Z^4$. For a word $A$ and a box $Q$ with sides
parallel to the axes let $A_Q$ be the mean of $T_vA$ over $v\in Q\cap\Gamma$. Averages are taken
inside $\omega$. Integrals exist by continuity.

**Lemma 2.** *Let $\omega\in\mathcal K$. For words $W,A$ there is a number $L_\Gamma(W,A)$ such
that*
$$
           |\omega(W\,A_Q)-L_\Gamma(W,A)|\le\varepsilon(R)\,\|W\|_*                          \tag{3}
$$
*for every box $Q$ with sides at least $R$, if a plane separates $W$ from all $T_vA$, $v\in Q$,
with distance at least one to the latter. Here $\varepsilon(R)\to0$ depends on $\omega,A,\Gamma$
and not on $W$, on the plane or on the position of $Q$.*

*Proof.* Orient $p$ such that $Q$ is above. Then $\omega(W\,T_vA)=\langle\Theta_pW,T_vA\rangle_p$,
since $\Theta_p^2=1$, and $\|\Theta_pW\|_p\le\|W\|_*$. Let $A^0$ be a translate of $A$ at distance
one above $p$. First let $\Gamma=\mathbb R^4$. Then $[A_Q]_p=m_Q(H,\mathbf P)[A^0]_p$, where
$m_Q(E,k)$ is the mean of $e^{-sE-\mathrm iu\cdot k}$ over a box in $s\ge0$ and $u\in\mathbb R^3$
with sides at least $R$. It is one at $E=0,k=0$ and at most $\min(1,1/(RE),2/(R|k_j|))$ elsewhere.
By dominated convergence in the spectral measure of $[A^0]_p$
$$
               \big\|[A_Q]_p-\mathsf E[A^0]_p\big\|\le\varepsilon(R),                         \tag{4}
$$
where $\mathsf E$ is the projection to the vectors invariant under all shifts. For
$\Gamma=\ell\mathbb Z^4$ let $R\ge\ell$, take for $A^0$ the translate of $A$ in the normal
direction only, and replace $\mathsf E$ by the projection to the vectors with $H=0$ and
$e^{\mathrm i\ell P_j}=1$. The shift from $A^0$ to the first point of the lattice in the normal
direction is $e^{-s_0H}$, which commutes with $m_Q$ and is one on the range of that projection.
This gives (3) with $L=\langle\Theta_pW,\mathsf E[A^0]_p\rangle_p$, which so far may depend on
$p$.

If two planes $p,p'$ both separate $W$ from one sequence of boxes with $R\to\infty$, the two
values agree. For parallel planes with the same orientation take boxes above both. For planes of
different axes, with any orientations, take boxes that are far away in both directions. The two
directions of one axis both agree with a direction of another axis. $\square$

Two disjoint boxes with sides parallel to the axes are always separated by a plane orthogonal to
an axis. So (3) holds uniformly for all boxes $Q$ outside a fixed cube that depends on $W$ and
$A$. For $\Gamma=\mathbb R^4$ we write $L(W,A)$. Then
$$
       L(T_vW,A)=L(W,A)=L(W,T_vA),\qquad
       L(W,A)=\ell^{-4}\int_{[0,\ell)^4}L_{\ell\mathbb Z^4}(W,T_yA)\,dy .                      \tag{5}
$$

**Lemma 3.** *Let $\omega\in\mathcal K$.*

1. *$L(W,A)=0$ if $A$ is odd.* 2. *If $A$ is even, $L(W,\Theta_pA)$ is the same number for all
planes $p$ of all axes. So $L(W,A)=L(W,RA)$ for the rotations $R=\Theta_p\Theta_{p'}$ by $\pi$ in
the plane of two axes.* 3. *If $A$ is even and $G$ lies above $p$, the complex conjugate of
$L((\Theta_pG)G,A)$ is $L((\Theta_pG)G,\Theta_pA)$.*

*Proof.* *Item 1.* Let $Q$ be above $p$ and $Q'$ its reflection. By (4)
$\omega((\Theta_pA_Q)A_Q)\to\|\psi\|^2$, $\psi=\mathsf E[A^0]_p$. Here
$\Theta_pA_Q=(\Theta_pA)_{Q'}$ up to a fixed shift of the box. So
$\omega(A_Q(\Theta_pA)_{Q'})\to-\|\psi\|^2$. By Lemma 2 with $W=A_Q$ and (2) the limit is the same
if $Q'$ is replaced by a box $Q''$ above $Q$. Let $p''$ be a plane between $Q$ and $Q''$, parallel
to $p$ and with the same orientation. Then
$$
     \omega\big(A_Q(\Theta_pA)_{Q''}\big)
        =\big\langle\Theta_{p''}A_Q,(\Theta_pA)_{Q''}\big\rangle_{p''} .
$$
The words $\Theta_{p''}A$ and $\Theta_pA$ are translates of each other. So both sides of this
product converge to the same vector $\varphi=\mathsf E[(\Theta_pA)^0]_{p''}$, and the limit is
$\|\varphi\|^2\ge0$. Hence $\psi=0$ and $L(W,A)=0$.

*Item 2.* For parallel planes the two words are translates. Let $p,p'$ belong to different axes
and $B=A-RA$. Reflections commute on even words, so
$\Theta_pB=\Theta_pA-\Theta_{p'}A=-\Theta_{p'}B$. By Lemma 2 and (2) the limit of
$\omega((\Theta_pB)_{Q'}B_Q)$ for separated boxes does not depend on their positions. With $Q'$
the reflection of $Q$ at $p$ it is $\|\mathsf E[B^0]_p\|^2\ge0$. The same with $p'$ gives
$\|\mathsf E[B^0]_{p'}\|^2\ge0$ for the opposite number. So both are zero, and $L(W,B)=0$ for all
$W$. Insert $\Theta_{p'}A$ for $A$.

*Item 3.* Let $Q$ be far above $G$. Then $\omega((\Theta_pG)G\,A_Q)=\langle G,GA_Q\rangle_p$. Its
conjugate is
$\langle GA_Q,G\rangle_p=\omega((\Theta_pA_Q)(\Theta_pG)G)=\omega((\Theta_pG)G\,\Theta_pA_Q)$,
since $A$ is even. Use Lemma 2. $\square$

**Lemma 4 (domination).** *For each even $A\in\mathcal W$ there is a number $\kappa(A)$ such that
for all $\omega\in\mathcal K$, all $p$ and all $G$ above $p$*
$$
 \boxed{\ \big|L\big((\Theta_pG)G,A\big)\big|\le\kappa(A)\ \omega\big((\Theta_pG)G\big)\ },\qquad
                  |\omega(A)|\le\kappa(A).                                                    \tag{6}
$$

*Proof.* Let $w$ be the largest width of $A$ along the axes. Take an allowed side
$\ell=3^k/2\ge\ell_0$ with $\ell>2w+4$ and $\kappa(A)=\sum_i|c_i|\,\|A_i\|_\ell$ for one
representation $A=\sum_ic_iA_i$ by products of marks. The words $\Theta_pA$ and $T_yA$ have the
same number. The second bound is (1).

By (5) it suffices to prove (6) for $L_{\ell\mathbb Z^4}(F,T_yA)$ with every $y$, where
$F=(\Theta_pG)G$. Write $A$ for $T_yA$ and $A'=\Theta_pA$. In this proof all averages are over
$\ell\mathbb Z^4$. A *stack of order $n$* is a product $Z$ of $2^n$ averages over boxes, each of
$A$ or of $A'$, such that $F$ and the boxes are separated by planes parallel to $p$ with gaps at
least $2\ell$ and all boxes are above $F$. Let $s_n(R)$ be the supremum of $|\omega(FZ)|$ over the
stacks of order $n$ with sides at least $R$, and $s_n=\lim_{R\to\infty}s_n(R)$. Then
$|L_{\ell\mathbb Z^4}(F,A)|\le s_0$.

*The Schwarz inequality.* Since $Z$ is even and above $G$,
$$
    |\omega(FZ)|^2=|\langle G,GZ\rangle_p|^2\le\omega(F)\ \omega\big(F\,(\Theta_pZ)\,Z\big).
$$
The boxes in $\Theta_pZ$ are below $F$, and they are averages of $A'$ or $A$ over
$\ell\mathbb Z^4$. Take the lowest one and move it above all others. By Lemma 2, with $W$ the
product of $F$ and the other averages, and by (2), the value changes by at most $C\varepsilon(R)$,
where $C$ depends on $F,A,n$. After $2^n$ such moves we have a stack of order $n+1$. So
$$
            s_n^2\le\omega(F)\,s_{n+1},\qquad
            s_0\le\omega(F)^{1-2^{-n}}\,s_n^{\,2^{-n}} .                                      \tag{7}
$$

*The bound for a stack.* The supports of all translates of $A$ and $A'$ by $\ell\mathbb Z^4$,
enlarged by one, cover on each axis a set of measure at most $2(w+2)<\ell$ modulo $\ell$. So there
is a grid of side $\ell$ whose faces have distance at least one from all of them. Let $p'$ be a
face plane parallel to $p$ between $F$ and the lowest box. Then
$|\omega(FZ)|\le\|F\|_*\,\omega((\Theta_{p'}Z)Z)^{1/2}$. The reflection at $p'$ preserves the
grid. So $(\Theta_{p'}Z)Z$ is an average of products of $2^{n+1}$ words $A$, $A'$ and their images
in different cells. By (1) it is at most $\kappa(A)^{2^{n+1}}$. Hence
$s_n\le\|F\|_*\,\kappa(A)^{2^n}$, and (7) gives
$s_0\le\omega(F)^{1-2^{-n}}\|F\|_*^{2^{-n}}\kappa(A)$ for all $n$. If $\omega(F)=0$ then $s_0=0$
by (7). Otherwise let $n\to\infty$. $\square$

**Lemma 5.** *Let $\omega$ satisfy (a)–(c), (e), and (1) with an additional factor $C$ on the
right that does not depend on the words, the cells or the grid. Then $\omega$ satisfies (1) with
$C=1$.*

*Proof.* Fix the grid and a face plane $p$ orthogonal to axis four, and let $\mathcal D$ be the
span of products of cell words above $p$. For a product $a$ of cell words in one slab between
neighboring face planes put it in the first slab above $p$ and let $\hat a[G]=[a\,T_{\ell e_4}G]$.
By (b) $\langle G',\hat aG\rangle=\pm\langle\hat a'G',G\rangle$, where $a'$ is the image of $a$
under the reflection at the center plane of its slab. This is again a product of cell words with
the same number $\|a\|=\prod_c\|A_c\|_\ell$. So $\hat a$ maps null vectors to vectors that are
orthogonal to $\mathcal D$ and lie in its closure, that is to zero. Hence it is well defined, and
$\hat a^*=\pm\hat a'$ on $\mathcal D$. As in (7), for $\psi=[G]$,
$$
   \|\hat a\psi\|\le\|\psi\|^{1-2^{-n}}\,\big\|(\hat a^*\hat a)^{2^{n-1}}\psi\big\|^{2^{-n}}
         \le\|\psi\|^{1-2^{-n}}\big(C_G\,\|a\|^{2^n}\big)^{2^{-n}} .
$$
The last step is the assumption for a product over the cells that contains $a$ and $a'$ together
$2^{n+1}$ times. So $\|\hat a\psi\|\le\|a\|\,\|\psi\|$. A product of cell words is, up to a sign
and a shift, a product $a_1a_2\cdots a_K$ over successive slabs, and its value is
$\pm\langle\Omega,\hat a_1\cdots\hat a_K\Omega\rangle$. $\square$

## 3. Extreme points and the decomposition

**Theorem 1.** *For $\omega\in\mathcal K$ the following are equivalent.*

1. *$\omega$ is an extreme point of $\mathcal K$.* 2. *$\omega$ clusters in the mean: for all
words $W,A$*
$$
 \boxed{\ \lim_{R\to\infty}\ \frac1{|Q|}\int_Q\omega(W\,T_vA)\,dv=\omega(W)\,\omega(A)\ }        \tag{8}
$$
*uniformly for boxes $Q$ with sides at least $R$ outside a fixed cube.*

3. *In the Hilbert space of $\omega$, for one or for each direction, every vector invariant under
all translations is a multiple of $\Omega$.*

*Proof.* *1 implies 2.* For odd $A$ use Lemma 3 and (a). For even $A$ it suffices to treat
$A+\Theta_pA$ and $\mathrm i(A-\Theta_pA)$. Both are invariant under $\Theta_p$. So let
$\Theta_pA=A$ for one plane $p$. Then $L(W,\Theta_{p'}A)=L(W,A)$ for all planes $p'$ and all $W$,
and $L((\Theta_{p'}G)G,A)$ is real, both by Lemma 3. In particular $\omega(A)=L(1,A)$ is real.
With $2\varepsilon\kappa(A)\le1$ put
$$
     \omega_\pm(W)=\omega(W)\pm\varepsilon\big(L(W,A)-\omega(A)\,\omega(W)\big).
$$
We show $\omega_\pm\in\mathcal K$. (a) holds since $L(1,A)=\omega(A)$ and $L(W,A)=0$ for odd $W$.
(b) is (5). (c) follows from (6). For (e), if $W$ has supports in $U$, so has $W\,T_vA$ for all
$v$ outside a compact set, because the complement of $U$ is compact. So $\omega(XW\,T_vA)=0$ for
these $v$, and $L(XW,A)=0$. For (d) let $W$ be a product of cell words and $p'$ a face plane above
it. For $Q$ above $p'$ the Schwarz inequality gives
$|\omega(WA_Q)|\le\omega(W\Theta_{p'}W)^{1/2}\,\|[A_Q]_{p'}\|$. The first factor is at most
$\prod_c\|A_c\|_\ell$ by (1), and the second is at most $C_A$. So $\omega_\pm$ satisfies (1) with
a factor $C$ that depends on $A$ only, and Lemma 5 removes it. Now
$\omega=\frac12(\omega_++\omega_-)$, so $\omega_+=\omega$. This is (8), and the uniformity is
Lemma 2.

*2 implies 3.* For $F,G$ above $p$ one has
$\langle G,\mathsf E[F]\rangle_p=L(\Theta_pG,F)=\omega(\Theta_pG)\,\omega(F)=\langle G,\Omega\rangle_p\langle\Omega,F\rangle_p$.
So $\mathsf E$ is the projection to $\Omega$, for each direction.

*3 implies 1.* Let the condition hold for one direction and $\omega=\frac12(\omega_1+\omega_2)$
with $\omega_i\in\mathcal K$. By (c) $0\le\omega_1((\Theta_pG)G)\le2\,\omega((\Theta_pG)G)$. So
there is a bounded operator $D$ with $\omega_1((\Theta_pG)G')=\langle G,DG'\rangle_p$. By (b) for
$\omega_1$ it commutes with all shifts. So $D\Omega$ is invariant,
$D\Omega=\Omega\,\omega_1(1)=\Omega$, and $\omega_1(G)=\langle\Omega,DG\rangle_p=\omega(G)$ for
$G$ above $p$. By (b) $\omega_1=\omega$. $\square$

**Theorem 2.** *There is a probability measure $\mu$ on the set of extreme points of $\mathcal K$
with*
$$
 \boxed{\ \omega_\infty(F)=\int\omega_\lambda(F)\,d\mu(\lambda)\qquad(F\in\mathcal W)\ },\qquad
   \lim_{Q,Q'}\omega_\infty\big(W_{Q'}A_Q\big)=\int\omega_\lambda(W)\,\omega_\lambda(A)\,d\mu(\lambda).  \tag{9}
$$
*Each $\omega_\lambda$ has the properties (a)–(e), clusters in the mean, and defines a Hilbert
space $\mathcal H_\lambda$ with $H_\lambda\ge0$, momenta $\mathbf P_\lambda$ and a unit vector
$\Omega_\lambda$, which is up to a factor the only vector invariant under all translations.*

*Proof.* The first formula is Choquet's theorem for the compact convex metrizable set of Lemma 1.
The second follows from Lemma 2 for $\omega_\infty$ and for each $\omega_\lambda$, from (8) and
from dominated convergence. The sides of the boxes tend to infinity, and a plane with distance at
least one from all supports of the $T_vW$ and the $T_uA$ separates them. The bound for dominated
convergence is (2). The rest is Theorem 1. $\square$

So $\omega_\infty$ clusters in the mean if and only if $\mu$ is concentrated at one point. This is
not decided here. We do not show that $\mu$ is unique. Two different
$\omega_\lambda,\omega_{\lambda'}$ are not equivalent in this sense: averages of words over boxes
that tend to infinity converge, between classes of words, to the number $\omega_\lambda(A)$ in
$\mathcal H_\lambda$ and to $\omega_{\lambda'}(A)$ in $\mathcal H_{\lambda'}$, and these differ
for some $A$.

## 4. The vacuum values of the bilinears

The six bilinears are two scalars $B_+,B_-$ with letters of equal chirality, and four components
$V_\nu$ with letters of opposite chirality, which form a vector. Let $\gamma$ multiply a letter of
charge $\pm1$ by $\mathrm i^{\pm1}$. By the charge rule of the supercurrent note, §3, a word has
the value zero in $\omega_\infty$ unless its charge vanishes modulo four. So
$\omega_\infty\circ\gamma=\omega_\infty$.

**Theorem 3.** *For each $\lambda$ there is $b_\lambda\in\mathbb C$, $|b_\lambda|\le C$, with*
$$
   \omega_\lambda(V_\nu(f))=0,\qquad \omega_\lambda(B_+(f))=b_\lambda\int f,\qquad
   \omega_\lambda(B_-(f))=\zeta\,\overline{b_\lambda}\int f ,                                  \tag{10}
$$
*with a fixed number $|\zeta|=1$. If $\omega_\lambda$ is an extreme point, so is
$\omega_\lambda\circ\gamma$, and its value is $-b_\lambda$. If $b_\lambda\ne0$ on a set of
positive measure, there are at least two inequivalent sectors.*

*Proof.* By (b) and the continuity in the profile $\omega_\lambda(\overline O_\alpha(f))$ is a
multiple of $\int f$. By Lemma 3 with $W=1$ it is invariant under the rotation by $\pi$ in the
plane of two axes. This rotation changes the sign of $V_\nu$ for the axes $\nu$ in that plane. By
Lemma 3 again $\omega_\lambda(\Theta_pA)$ is the conjugate of $\omega_\lambda(A)$, and $\Theta_p$
maps $B_+$ to a multiple of $B_-$, since it exchanges the chiralities. It is antilinear, so it
commutes with $\gamma$. Hence $\gamma$ preserves (a)–(d). It preserves (e), because it preserves
$\omega_\infty$. So it maps $\mathcal K$ and its extreme points to themselves. $\square$

By (9) the mean of $|b_\lambda|^2$ is the average at infinite distance of the two-point function
in $\omega_\infty$ of $B_+$ with its reflection, that is of $B_+$ with $B_-$. We do not know
whether it is zero.

## 5. Short distances in almost every sector

This section uses Theorem 1 of the short-distance note. The radius one of the supports in its §1
can be replaced by any fixed number $\rho$. The radius enters there in the number of roots in
Lemma 1 (a) and (c), which costs $C\rho^4$, and in the choice of the faces in Theorem 2, which
needs $\rho a_q$ to be much smaller than the cell side $3/2$ there. The latter holds for
$q\ge q(\rho)$, and (16) of the products note covers the finitely many other $q$. So only the
constants depend on $\rho$.

**Theorem 4.** *Let countably many products $\prod_i\Phi_i(f_i)$ be given, each with bilinears and
currents only and with disjoint supports. There are a subsequence $q_j$ and a set of full measure
$\mu$ such that for all $\lambda$ in this set and all these products*
$$
   \widehat S_q^{\,n_F}h^{n_\lambda}\,\omega_\lambda\Big(\prod_i\overline O{}_i^{[q]}(f_i^{(q)})\Big)
         \longrightarrow\Big\langle\prod_i\Phi_i(f_i)\Big\rangle_0\qquad(q=q_j\to\infty).         \tag{11}
$$
*So for almost every $\lambda$ the even and the odd subspace of $\mathcal H_\lambda$ are infinite
dimensional, and the conserved current of the supercurrent note is not zero in $\omega_\lambda$.*

*Proof.* *The marks.* $\overline O{}^{[q]}$ is the combination of marks $\overline O$ with the
coefficients of $O^{[q]}$. For a bilinear the two differ by the number
$\omega_\infty(O^{[q]}(f))-a_0^{-4}\omega_\infty(O^{[q]}(\chi))\int f$. For one label Theorem 1 of
the short-distance note gives $h^2\omega_\infty(O^{[q]}(f^{(q)}))\to0$, uniformly in the point
$z_q$. Split $\chi$ into at most $C(a_0/a_q)^4$ profiles at the scale $a_q$. Since
$\int f^{(q)}=a_q^4\int f$, also the second term, multiplied by $h^2$, tends to zero. So that
theorem holds for the marks $\overline O{}^{[q]}$ too.

By §6 of the products note the lifts are covariant under the reflections. So $\Theta_p$ maps the
marks $\overline O{}^{[q]}$ to marks of this kind.

*The variance.* Let $\mathcal X_q$ be the normalized word on the left of (11), and $\Phi$ the
product of the free fields. Odd words have value zero on both sides. For even words shift the
supports to $a_q\le x_4\le3a_q$, which is allowed by (b). By (9) with $W=\Theta_p\mathcal X_q$, by
(4) and by $H\ge0$, for each $T\ge0$
$$
  \int|\omega_\lambda(\mathcal X_q)|^2d\mu=\|\mathsf E[\mathcal X_q]\|^2
      \le\|e^{-Ta_qH}[\mathcal X_q]\|^2=\omega_\infty\big((\Theta_p\mathcal X_q)\,T_{2Ta_qe_4}\mathcal X_q\big)
      \longrightarrow\big\langle(\Theta\Phi)\,T_{2Te_4}\Phi\big\rangle_0 .                      \tag{12}
$$
The norms are those of $\omega_\infty$. For $T\to\infty$ the right side tends to
$|\langle\Phi\rangle_0|^2$, because the free propagators decay. And
$\int\omega_\lambda(\mathcal X_q)d\mu=\omega_\infty(\mathcal X_q)\to\langle\Phi\rangle_0$. So
$\int|\omega_\lambda(\mathcal X_q)-\langle\Phi\rangle_0|^2d\mu\to0$. A subsequence converges
almost everywhere, and a diagonal subsequence does so for all given products.

*The consequences.* Choose a countable family that contains the Gram matrices of Theorem 3 of the
short-distance note for each $n$. The limits are positive definite. So almost every
$\mathcal H_\lambda$ has $n$ linearly independent vectors of each parity for each $n$. By Theorem
4 there the conserved current is $\Lambda_q\overline O{}^{[q]}(\sigma_qS+\tau_qT)$ with
$\Lambda_q>0$, $|\sigma_q|\to1$ and $\tau_q\to0$. Include in the family the words with two
currents. The two-point function of the current with its reflection, multiplied by
$\widehat S_q^{\,2}h^2\Lambda_q^{-2}$, has a limit that is not zero. $\square$

The convergence in the mean square holds for every product and without a subsequence. We have no
bound in $q$ that is uniform for almost every $\lambda$, so (11) is stated for a countable family.

*Remark on open work.* The note on the action of the supercurrent, in pull request #855, has the
identity
$$
 \omega_\infty\big(\big[\bar J(\partial f_1)-\bar J(\partial f_2)\big]J(\partial f)\,B_\pm(g)\,W\big)
       =a\sum_\nu t^\nu\,\omega_\infty\big((\partial_\nu B_\pm)(g)\,W\big),\qquad a\ne0,
$$
for cutoff functions that are one near $\operatorname{supp}g$, with disjoint supports of the four
factors and with $W$ separated from $\operatorname{supp}f_1$, the largest of these supports. If it
holds, it is an equation of the form (e), with $U$ the complement of $\operatorname{supp}f_1$.
Then every $\omega_\lambda$ satisfies it with the **same** number $a$. So the normalization of the
current would not depend on the sector.

## 6. The sector in which charges are to be defined

**Theorem 5.** *Let $\omega\in\mathcal K$, let $G$ be a word above $p$ with
$\omega((\Theta_pG)G)=1$, and $A$ a word. The averages of $\omega((\Theta_pG)\,T_vA\,G)$ over
boxes $Q$ outside a fixed cube converge, as the sides tend to infinity, to one number, which is
the same in all directions. If $\omega=\omega_\lambda$ is an extreme point, this number is
$\omega_\lambda(A)$. For the current it is zero.*

*Proof.* Take $W=(\Theta_pG)G$ in Lemma 2 and in (8). An odd word $A$ gives zero by Lemma 3.
$\square$

The averages themselves are defined between classes of words. We do not show that they are bounded
forms. But by (6) the **limit** extends to a bounded form on the Hilbert space. For a general
vector we define its averages at infinity by this extension. In this sense the statement holds for
every vector state. A *domain wall* is a state in which the averages of some $A$ over boxes on its
two sides tend to different numbers. By Theorem 5 no vector state of any $\omega\in\mathcal K$ is
of this kind. This includes $\omega_\infty$ itself before it is split. A state with the same
limits $\omega_{\lambda'}(A)\ne\omega_\lambda(A)$ on all sides is not in $\mathcal H_\lambda$
either.

**The conditions.** For the charges of E12–E14 we propose the following sector.

* *Vacuum.* One extreme point $\omega_\lambda$ in the set of full measure of Theorem 4. It is a
  component, in the sense of Theorem 2, of the limit $\omega_\infty$ of finite boxes with spin
  antiperiodic on all four axes, trivial center flux and the cutoff removed first. We do not show
  that $\omega_\lambda$ is itself a limit of boxes. No phase of $b_\lambda$ is preferred.
* *States.* $\mathcal H_\lambda$ with the dense domain $\mathcal D_\lambda$ of the classes of
  words above $p$. They come from the vacuum by gauge-invariant fields of compact support. Each of
  them is $e^{-\varepsilon H}$ applied to another class, so its energy distribution has an
  exponential moment.
* *Boundary condition at infinity.* Averages of every word over boxes with growing sides are those
  of $\omega_\lambda$, in all directions, and the averages of the current are zero.
* *Cutoffs.* A charge is to be a limit of $J_\mu(\partial_\mu f_R)$ with $f_R\in C_c^\infty$ equal
  to one on a growing region, acting inside products of words. By (e) the value does not change if
  $f_R$ is changed by a function whose support meets no other support of the word.

This does not show that a charge exists. For that one needs a bound of the flux through
$\operatorname{supp}\nabla f_R$ between vectors of $\mathcal D_\lambda$, without a mass gap.
Theorem 5 controls only averages in the mean over four-dimensional boxes.

**What is not excluded.**

* *Averages in space at a fixed time.* A process $\sigma(t)=\pm1$ with correlation $e^{-2m|t|}$,
  constant in space, satisfies the positivity on all axes, translation invariance and bounds like
  (1), and it clusters in the mean. Its averages over space at a fixed time do not converge to a
  number. We have no Lorentz invariance that would exclude such a mode. So a vector with
  $\mathbf P=0$, $H>0$, or with $H=0$, $\mathbf P\ne0$, is not excluded, and an average over time
  is needed in the conditions above.
* *Strings.* An infinite string has codimension two, and averages over boxes do not see it. String
  sectors are excluded here by the choice of trivial center flux and of the domain
  $\mathcal D_\lambda$, and not by a theorem. A state with an infinite string is not constructed.

## 7. What this gives and what it does not

* **D12.** The first clause asks to select a vacuum representation with positive energy and to
  establish a cluster or extremality axiom for its local algebra. Theorems 1 and 2 give the
  extremality part for the functional on separated words, conditional on the packets. The axiom is
  extremality in $\mathcal K$, or equivalently clustering in the mean. It holds for almost every
  component, and several vacua are allowed. No rule selects one component, the shift in each axis
  direction has $H\ge0$ but no forward cone is shown, and a local algebra of operators is not
  constructed. For the second clause §6 gives conditions and separates walls from vector states.
  For strings it gives only a convention. The gate depends on D08 and D11, which are partial, and
  it stays partial.
* **D08.** The invariant vector is unique in each sector. Lorentz transformations are still
  missing.
* **D11.** Almost every sector is nontrivial at short distance. There is still no interaction
  witness.

It does not give the following.

* Clustering without an average, a rate, a mass gap, or a value of $b_\lambda$.
* Uniqueness of the measure $\mu$ or of the four-space limit, or a choice of $\lambda$ by finite
  boxes with a source.
* Sectors for words with coincident supports, for fields of dimension four, or for measured tags.
  There the functional is invariant only under $a_0\mathbb Z^4$. The same proofs with
  $a_0\mathbb Z^4$ in place of $\mathbb R^4$ would give a decomposition whose parts may break
  continuous translations.
* The rotations by $\pi/2$ in a single component. The functional $\omega_\infty$ is invariant
  under all proper signed permutations. The conditions (a)–(e) keep of this only the rotations by
  $\pi$ on the values $\omega(A)$ of even words. The permutations map $\mathcal K$ and its extreme
  points to themselves, and $\mu$ can be averaged to be invariant under them. But a component may
  break them. E12–E14 use the covariance of the current, so this matters there.
* Unbroken or broken supersymmetry.

## 8. Finite check

    python3 -I -B -W error check_overlap_clustered_sectors_dec25.py

The [checker](check_overlap_clustered_sectors_dec25.py) tests finite statements used above.

* The reflections in spin space, for one orientation: $\Theta_p^2=1$, commuting on pairs, with the
  reversed order. The rotation by $\pi$ fixes the two scalars and changes the sign of exactly the
  two components of the vector in its plane. $\Theta_p$ exchanges the two scalars.
* A constant odd mode. The matrix of $\Theta_p$ on odd marks is unitary with $\Theta_p^2=1$, so it
  is symmetric. The two-point function is antisymmetric, so the form in (c) has trace zero.
  Positivity on one axis forces it to vanish. In item 1 of Lemma 3 a second box plays this role.
* Transfer matrix models with two ground states of different weight. The averages of a word far
  below and far above a reflected pair agree with one number, the mixture formula (9), and this
  number obeys (6). For stacks of up to 128 averages over long time windows the program tests the
  Schwarz step, its iteration and the bound of a stack in the proof of Lemma 4, and for up to 4
  averages the move of the lower windows to the top. It also tests that a mixture is not extreme
  and that a part clusters.
* Lemma 5 in such models, for products of up to nine words and a second functional that is at most
  $9/4$ times the first. The rates are attained by long products, so they cannot be made smaller.
* The process of §6: positivity on both axes for words with up to three points (in time the test
  would also pass without the reflection, so it does not test the reflection), translation
  invariance, and averages over boxes that tend to zero. That the correlation at two fixed times
  does not decay in space holds by definition.
* The choice of the faces in (2) and in the proof of Lemma 4.

It does not test (1), any limit, the average over $\lambda$, or an interacting integral. The
windows are in time only.

## 9. Review

A separate agent of the author's model family read this note against its cited sources, with the
task of finding errors. It is an AI review and it shares blind spots with the author. Given the
cited theorems it confirmed Lemmas 1–5 and Theorems 1–5 by hand, and it looked for counterexamples
to Lemma 3. With its own fermionic transfer matrix it tested the positivity on both sides of a
plane and the adjoint identity of Lemma 5. The signs in Lemma 3 it checked by hand only. It
changed the first version of the checker in 27 places, and 8 changes passed.

It found one false definition. In the first version (e) spoke of all words separated from $X$.
Then it does not contain the conservation of the current, and the statements on the current and on
#855 were false. The set $U$ in (e) is its repair. The factor $\widehat S_q^{\,2}h^2$ in the proof
of Theorem 4, the reflection of $B_+$ after Theorem 3, the origin of $\omega_\lambda$ in §6 and
the item on rotations in §7 are also corrections of false or missing statements. It asked for the
reasons on the radius in §5, on the separation of the boxes in Theorem 2 and on the null vectors
in Lemma 5, for a weaker statement on D12, and for an honest description of the checker, which has
been extended since. It did not check the packets, the November inputs, the proofs of the cited
theorems, or the remark on coincident supports in §7. In the short-distance note it traced only
where the radius enters, and in #855 it read only the statements. It did not judge a grade.

In a second reading, of the changed passages and the changed checker only, the same agent accepted
the repairs. It made 25 changes to that version of the checker, and 9 passed: two because a
tolerance was loose, which has been reduced since, three because of slack or because the test
cannot see them, and four because they are equivalent or nearly so.

The author reports two errors of sign found before this review, in the order of factors under
$\Theta_p$ and in the rule for the two orientations of a plane.

A reading by another model family is needed. It should start with Lemma 2 and Lemma 4.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
