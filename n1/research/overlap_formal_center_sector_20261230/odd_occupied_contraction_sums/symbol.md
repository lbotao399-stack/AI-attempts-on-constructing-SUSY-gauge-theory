# The complete free ordered contraction

All symbols in this section are **cover comparisons**. Use the
physical dimensions and notations of [README](README.md).
Use the auxiliary smooth column after any measured word.
The measured box is never replaced inside a word.

## 1. Solve on the retained rectangular spaces

Use the centered cell, $p\in[-\pi,\pi]^4$,
$q_l=(p+2\pi l)/L$, $|l_j|\le(L-1)/2$. Write
$$
 t_l=L^{-1/2}h_L(q_l)^4,\quad
 h_L(q)=\prod_j\frac{\sin(Lq_j/2)}{L\sin(q_j/2)},\quad
 X_l=-{\rm i}(\gamma\cdot v_M(q_l))_{-+},\qquad
 Y=\sum_l t_l^2 X_l=X_{LM}(p).
$$
Use the removable values of the geometric sums and the smooth
band of A/bands (1)–(5), including at width $M=1$. The graph
$X_0$ itself has a pole. $Y$ denotes the free coarse graph
over plus, distinct from the displaced output graph in
A/determinant (5). The last equality follows by grouping
the $LM$ aliases with $h_{LM}(q)=h_L(Mq)h_M(q)$ and the
factor $1/M$. This is N (119.17) for this column.
Let $S$ be the row with entries $t_l$, $X=\mathrm{diag}(X_l)$
and $H$ the coarse projection. At nonzero real $p$, $P$
and $H$ project onto the graphs $X$ and $Y$.

Put $\alpha=e^{\zeta/2}$, $\beta_w=\alpha^2$.
The columns are $A_F u=(u_+,\alpha S u_-)$,
$A_G w=(\alpha S^\dagger w_+,w_-)$.
A dagger here reflects real momentum and then continues.
No wave factor is conjugated. Set
$$
 D_w=(1+\beta_w YY^\dagger)^{-1},\quad F_w=Y^\dagger D_w .
$$
For the undressed compression with target $(f,g)\in F_+\oplus G_-$
the unique preimage $(u,w)\in\mathrm{ran}P\oplus\ker H$ is
$$
 \begin{aligned}
 w_-&=D_w(g-\alpha S X f),& w_+&=-F_w(g-\alpha S X f),\\
 u_+&=f-\alpha S^\dagger w_+,& u_-&=X u_+ .
 \end{aligned}                                                       \tag{1}
$$
Substitute in $u_++\alpha S^\dagger w_+=f$,
$\alpha S u_-+w_-=g$. Denote the two rows of this inverse
$J_0$ by $K_0,T_0$. The free counterpart of the actual
contraction, $\mathcal M_0=K_0 A_F$, consequently is
$$
 \boxed{\quad
 \mathcal M_0=
 \begin{pmatrix}
 1-D X & D\\ X-XD X & X D
 \end{pmatrix},\qquad D=\beta_w S^\dagger F_w S .
 \quad}                                                             \tag{2}
$$
At $p=0$ both principal bands are minus, all $t_{l\ne0}=0$
and $t_0=L^{-1/2}$. Directly the solution is
$w_+=\sqrt L f_0/\alpha,\ w_-=0,\ u_{+,0}=0,\
 u_{-,0}=\sqrt L g/\alpha$. For $l\ne0$ it is
$(f_l,X_l f_l)$. Thus $\mathcal M_0$ is minus projection
on alias zero and the oblique map $(f_l,g_l)\mapsto(f_l,X_l f_l)$
on every other alias. There is no omission of the zero fiber.

## 2. Pole subtraction on a fixed strip and wave disk

At $\zeta=0$ write $D_1=(1+YY^\dagger)^{-1}$,
$F_1=Y^\dagger D_1$ (one refers to $\beta_w$).
The combinations
$$
 F_1=H_{+-},\quad YF_1=H_{--},\quad F_1Y=1-H_{++},
 \quad D_1=1-H_{--},\quad D_1Y=H_{-+}
$$
are bounded on a fixed complex $p$ strip independent of the
widths by A/bands §2. If $C_H\ge1$ dominates these bounds, take
a closed wave disk of radius $r>0$ with
$(e^r-1)C_H\le1/4$. Write
$U=(1+(\beta_w-1)YF_1)^{-1}$ and
$V=(1+(\beta_w-1)F_1Y)^{-1}$. Each has norm at most $4/3$.
Then $D_w=U D_1$, $F_w=F_1 U$, $YF_w=YF_1 U$,
$F_wY=V F_1Y$ and $D_w Y=U D_1Y$. In particular
$Y-\beta_w YF_wY=D_wY$ stays bounded through the pole.

Set $a_l=\prod_\mu(1+|l_\mu|)^{-4}$ and
$Z=\sum_{l\ne0}t_l^2 X_l$. On a slightly thinner strip
$$
 |t_l|\le C L^{-1/2}a_l,\quad |t_0|\ge cL^{-1/2},\quad
 \|X_l\|\le CL/|l|\ (l\ne0),\quad \|Z\|\le C.                        \tag{3}
$$
The first two follow from the geometric sums, the third
from the cone bound of A/bands §2, the fourth by summability.
In the principal block of the lower-left entry of (2) use
$t_0^2 X_0=Y-Z$ to obtain
$$
 t_0^2 (\mathcal M_0)_{-+,00}
   = D_wY-Z+\beta_w(YF_w Z+ Z F_wY-Z F_w Z).                         \tag{4}
$$
The products with one principal index use
$t_0 X_0 F_w=(YF_w-ZF_w)/t_0$ and
$F_w t_0 X_0=(F_wY-F_w Z)/t_0$, also with $D_w$ on the left
for the $T_0$ row. These formulas remove the pole and agree
at zero with the direct solve by continuity and uniqueness.
The projection-range inverse identities continue from the
real cube.

After setting aside the plus identity and the diagonal
$1_{l=m\ne0}X_l$ of the lower-left entry, every block in
(2) costs at most $CL a_l a_m$. For example the
off-principal product with $X$ at both ends costs
$C(\sqrt L a_l)(\sqrt L a_m)$ and (4) handles the
exceptional pair. The inverse cell transform to offsets
$r_1,r_2$ contributes $L^{-4}$ and bounded phases
$e^{i q_l r_1-i q_m r_2}$. Thus the remainder at each
offset pair costs $CL^{-3}$, hence at most $CL$ summed
over either offset at fixed other one. The diagonal set
aside here is crucial. Bounding its aliases separately
would lose powers of $L$.

## 3. Summing the nonprincipal diagonal without an offset loss

Here is the step controlling individual rows **and** columns.
At fixed complex $p$ in the strip take the finite Fourier transform
in $l\in(\mathbb Z/L)^4$ of $X_l$ with value zero at $l=0$.
The true offset block has an additional phase
$e^{ip(r_1-r_2)/L}$ of bounded modulus.

Use smooth dyadic shells $|l|_\infty\asymp N$, from bounded
$N$ to $N\asymp L$. For clarity take a smooth cutoff equal
to one on the unit cube and zero outside twice that cube.
At the bottom keep the cutoff at radius 16 with the origin
deleted, then telescope successive doubled radii up to the
last radius $\le L/8$ and use one minus the last cutoff
for the top. Take $L$ sufficiently large. Only the top
crosses the alias seam, on which the sampled function is
periodic since the period in $q$ is $2\pi$. For a shell
sequence $B_l$ one has
$$
 |\mathrm{supp}\,B|\le C N^4,\qquad
 \|\nabla_\mu^j B_l\|\le C_j L N^{-1-j},\quad 0\le j\le6 .
$$
Indeed on each enlarged shell, away from the fixed bottom,
the distance of $q_l$ to zero modulo the period is at least
$cN/L$ in its real part. Complex polydisks of radius
$c'N/L$ fit the cone and strip of A/bands §2 with bound
$CL/N$, also across the outer cube faces by periodicity.
Cauchy's estimate in $q$, the factor $2\pi/L$ per alias
derivative, and integration along each unit difference
give the result. Six steps enlarge the support by only a
fixed factor. On the bounded bottom use the trivial finite
difference bound from (3), absorbing the fixed radius.

For $d$ the largest cyclic coordinate distance of $r_1-r_2$
from zero modulo $L$, six differences in that coordinate
multiply the discrete transform in modulus by
$(2\sin(\pi d/L))^6\ge(4d/L)^6$. Combining with the trivial
estimate gives
$$
 \left\|L^{-4}\sum_l e^{2\pi i l\cdot(r_1-r_2)/L} B_l\right\|
 \le C L^{-4}N^4(L/N)(1+Nd/L)^{-6}.                                 \tag{5}
$$
The sum of the last weight over either offset is $\le C(L/N)^4$,
by counting annuli of thickness $L/N$. Thus a shell costs
$CL/N$. The dyadic sum is $O(L)$ including the top, with
no logarithm. Every estimate is uniform in $p$ and the
wave disk, with a pointwise offset envelope independent of
either variable.

Only the **whole** offset symbol is claimed periodic analytic
in $p$. Reindexing aliases on opposite faces, including the
factor $e^{iq_l r_i}$ at one endpoint and its inverse at the
other, gives this periodicity. Move the four contours by a
fixed smaller width with signs chosen by the cell displacement
$z$. The full coefficient at that displacement costs
$e^{-c|z|_1}$ times the preceding offset envelope. It follows that
for any fixed $j\ge0$, either row or column, with norm on the
spin-color block,
$$
 \max\left\{\sup_{r_1}\sum_{r_2,z},\
            \sup_{r_2}\sum_{r_1,z}\right\}
   e^{c'|z|_1}(1+|z|_1)^j
   \sup_{|\zeta|\le r}\|\mathcal M_0(r_1,r_2,z)\|
              \le C_j L.                                           \tag{6}
$$
Here and below the summands follow the displayed summation
operators. The same bound applies to the complement and the
half-identity subtraction. The argument takes the absolute
value **after** the convolution coefficient is formed, before
any incoming tensor, stochastic integration or matching sum.

## 4. The inverse itself in the two lattice units

The fine-to-fine part $K_0|_{F_+}$ is the first column of
(2). The coarse-to-coarse part $T_0|_{G_-}$ is the stack
$(-F_w,D_w)$ with a fixed-strip bound. Each remaining block
in (1) with one fine alias costs $C\sqrt L\,a_l$ by (3) and
the single-index cancellations of §2. Its one inverse cell
transform therefore costs $CL^{-3/2}$ per fine offset, times
$e^{-c|z|_1}$ after contour displacement. Summation over
the $L^4$ possible fine offsets gives $CL^{5/2}$ in the
other direction. These estimates are for the inverse blocks
themselves, without any incoming projection.

Assign weight $w_i=1$ at fine arguments, $w_i=L^2$ at coarse
arguments. Take row sums with $w_{\rm column}/w_{\rm row}$
and column sums with $w_{\rm row}/w_{\rm column}$. In each
case interior weights cancel in products. Thus either mixed
block costs at most $C\sqrt L$ in both weighted sums.
In particular the entire inverse $J_0$ costs $CL$ in these
units, and reflection preserves the bound by interchanging
the two sums. This is an estimate device. No field, measure,
orthogonal projection, trace or adjoint is rescaled.
