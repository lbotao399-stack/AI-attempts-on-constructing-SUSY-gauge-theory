# A homogeneous test of both remaining instanton arrows

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Assume the physical hypotheses of
[First arrow](first-arrow.md), [Second obstruction](second-obstruction.md)
and [Four products](four-products.md), with the list inputs through
$N=16$. In particular assume $\xi\ne0$. Use fixed independent bases
on the physical graded lines. Keep $t=\theta_1\theta_2$ and the total
local differential $D$ of [Translation square](translation-square.md).

Write $C=C_4$, $F=C_6$ and $W$ for the line at $(16,4)$. Set
\[
      XX=pZ,\quad SC=uZ,\quad XC=bW,\quad SF=cW
\]
in graded cohomology. Put $\Delta=lu-kp\ne0$ and let $d_U\ne0$
be the coefficient of Second obstruction (1) in the chosen units
of $U,W$. The following coefficient $r$ uses **only the top**
of the total complex:
\[
       [p\,\widehat S\,\widehat C-u\,\widehat X\,\widehat X]
                            =[t r F].                               \tag{1}
\]
We prove that it is unambiguous and nonzero. If $d_1 U=a_C C$
and $d_1 V=a_Z Z$, put $J=\Delta b+r c$. Then
\[
                 \boxed{\quad a_C J=-p\,\xi\,d_U .\quad}             \tag{2}
\]
In particular, when $p\ne0$, the calculation of $a_C$ needs
no input multiplication on the odd partner $U$. The value
of $a_Z$ is fixed by the first equation of Four products (4).
If $p=0$ and $J\ne0$, **both** arrows vanish. We obtain an
alternative involving only ordinary products in §3 below.

## 1. Existence of the homogeneous coefficient

Use the closed filtered lift $C$ of dimension eleven. It extends
to a $D$-closed lift $\widehat C$ with the same total dimension:
the degree-one and degree-two residuals have $(N,n)$ bounded
at $(11,9/2)$ and $(12,11/2)$, respectively. The weight $9/2$
lines require $N\ge14$, and there is no weight $11/2$ line in
this cut. The ambiguity in positive degrees is removed by the
same argument at $(11,5),(12,6)$, since $F$ first occurs at
$N=14$. The other lifts and their ambiguities were treated in
Translation square §2.

There is a full local solution
\[
  D\widehat v=p\,\widehat S\,\widehat C
                      -u\,\widehat X\,\widehat X-t r F,\qquad
                         w(\widehat v)\le27/2 .                     \tag{3}
\]
Here $F$ is a closed lift through fifteen, which exists by the
support in Physical §3 since there is no lower target. Indeed,
the zero-form residual cancels in top cohomology at $(12,4)$
in $(N,n)$ notation. The only lower weight-four line through
this bound is $C$, of different charge. The degree-one residual
at $(13,5)$ is exact and the degree-two one at $(14,6)$ leaves
precisely $F$. For a difference of choices subtract boundaries
at $(12,9/2)$ and then $(13,11/2)$, where the classes vanish.
The last difference is therefore exact. This also proves (1)
on the associated graded and shows why neither an arbitrary
choice of descent for $Z$ nor a ratio $u/p$ is needed. All
zero-form changes of representative by ordinary boundaries can
be made by total boundaries first. The remaining positive form
changes then have the ambiguities just treated.

## 2. The signed equation on the source

Use $\widehat x,\widehat w$ of Translation square (2).
For total cycles $A,B,C'$ choose $\mathcal A(A,B,C')$ with
\[
      D\mathcal A(A,B,C')=(AB)C'-A(BC').
\]
Only the filtered associator homotopy on these inputs is needed.
Form the odd field of total dimension at most $33/2$
\[
 \begin{aligned}
 \widehat H={}&p\big(\widehat x\,\widehat C-
               \mathcal A(\widehat S,\widehat S,\widehat C)\big)
                    -\widehat S\,\widehat v\\
              &-u\big(\widehat w\,\widehat X-
                \mathcal A(\widehat S,\widehat X,\widehat X)\big).
 \end{aligned}
\]
Using (3) gives
\[
 D\widehat H=-p\,\xi\,\widehat C+
         t\big(-p k XC+u l CX+r SF\big).                             \tag{4}
\]
The two orders $XC,CX$ need only coincide in the ordinary graded
cohomology. In particular no condition on an arity-four
homotopy is being imposed.

Write the top zero-form class of $\widehat H$ as $h U$.
This class exists by (4) since the zero-form variation is at
$N=10$, below the assigned $N=14$. Thus $h a_C=-p\xi$.
On the top total complex the same equation gives $h d_U=J$
by (1) of Second obstruction, since the two-form coefficient
of $\widehat H$ contributes only a boundary. This proves (2).
The projection is taken before admitting any arrows from
higher $N$. No four-dimensional Hilbert-space inverse occurs.

## 3. Nonvanishing of $r$ and an ordinary-product ratio

Use the units of First arrow §2, also taking $B^3S$ as
the limiting unit of $F$ and any fixed limiting list unit
of $W$. The nonzero list class of $B^3S$ follows as for
$A_m$ in [Descendant products §2](descendant-products.md)
at $N=14$, since an incoming list would have one ghost
and no derivatives. Extend its descent computation (5)
to $m=2$ for $\widehat C$. The two new preimages are
$B^2J_i$ and $5B^3/6$, at $N=11,12$. Their specified
images are independent by order, spin and the same axis
test. The upper cut and the bounded homotopy argument apply
by §1 of this note.

In the calculation of $r_j$ in moving coordinates first
subtract the two products with their **measured** factors
$p_j,u_j$. The total input bound is $N=12$. Its zero-form
projection cancels by definition, so (6) of Descendant
products applies to this difference. The same bounded
row can be applied separately to the two measured columns
by linearity, keeping its sum as the only invariant answer.
In that row the degree-zero and degree-one limiting coefficients
are tree boundaries since they vanish on the axis. The
degree-two readings of (7) there are $-2/3$ for $(m,n)=(0,2)$
and $-1/2$ for $(1,1)$. Thus
\[
     r_j=(-2/3+o(1))p_j+(1/2+o(1))u_j,\qquad
          \frac{r_j}{l_j u_j-k_j p_j}\longrightarrow -2/3 .          \tag{5}
\]
The relative conclusion uses the noncancellation bound of
First arrow (5). It would not follow from the absolute
$o(1)$ accuracy of the two descendant measurements alone.
In particular $r_j$ is nonzero eventually. It is $r$ times
the nonzero scalar
\[
             \frac{\sigma_S\sigma_X^2\sigma_C}
                         {R_j^2\sigma_Z\sigma_F},
\]
by the coordinate rules of First arrow (3). This proves
$r\ne0$.

Put $b_j=\sigma_X\sigma_C b/\sigma_W$ and
$c_j=\sigma_S\sigma_F c/\sigma_W$. If $c\ne0$ then
\[
                 \lim_j\frac{b_j}{c_j}
                      =-\frac23\,\frac{\Delta b}{r c}.             \tag{6}
\]
Indeed $r_j/\Delta_j$ equals
$(\sigma_X\sigma_C/(\sigma_S\sigma_F))\,r/\Delta$
with $\Delta_j=l_j u_j-k_j p_j$. Hence $J=0$ is
equivalent to the ordinary-product ratio in (6) tending
to $2/3$. If $c=0$ it is equivalent to $b=0$.
These statements do not assume a nonzero measurement at
dimension eighteen. Each product can be read by the two
radial profiles of Descendant products §1 on full closed
inputs, projecting on the graded line after the expansion.
That comparison needs the two-label cut at dimension
eighteen and the corresponding fixed separating exteriors.

If $J\ne0$ equation (2) determines $a_C$ even for $p=0$.
When $p\ne0$, $a_Z=p a_X/v$ with $YX=vV$ and $a_X$ of
First arrow, since $v$ is then nonzero. When $p=0$ and
$J\ne0$ the equality of ranks gives $a_Z=0$ too. Finally,
$J=0$ forces $p=0$ but does not by itself decide the two
maps. Neither (5) nor the first-order translation tests
evaluate the ratio (6).

[Checks](test_np_second_arrow.py) treat the cuts, signs,
changes of units and the exceptional zero cases.
