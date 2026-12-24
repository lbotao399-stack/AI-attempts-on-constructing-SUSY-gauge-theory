# A strictly positive fluctuation term in the retained quadratic

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15, B08.5. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [operators (1)–(3)](overlap_full_activities_operators_dec24.md)
at **2d60647524b9ac2eb9a3da4aa20ad581aacb0277**.
Use real part to mean the Hermitian part of a matrix.
Here $M$ is the coefficient of $\chi_b^TC'M\chi_b/2$ in
the actual logarithm at identity coarse links and zero tags,
including all hard and nonroot frame integrations. We prove
for every allowed thermal momentum $p$, $b=3,9$ and $0\le m\le1$,
$$
 \boxed{\displaystyle
 c\left(m+\sum_{\mu\ \mathrm{axes}}|e^{\mathrm i p_\mu}-1|^2
                       +\beta^{-1}\right)1
           \le\operatorname{Re} M(p)
           \le C\left(m+\sum_{\mu\ \mathrm{axes}}|e^{\mathrm i p_\mu}-1|^2
                       +\beta^{-1}\right)1 .}                       \tag{1}
$$
The constants are positive and independent of $\beta,n,m$ for
sufficiently large $\beta$ on [the stated sequence](overlap_full_activities_target_dec24.md).
At $m=0$ the scalar mass reading in operators §1 is between
$c/\beta$ and $C/\beta$. These statements concern the unintegrated
quadratic in the retained variables. Higher-degree terms in the
logarithm remain.

## 1. The exact coefficient of $\beta^{-1}$

Use $A_b(v,0)$ of [jets §3](overlap_full_activities_jets_dec24.md)
with the hard variables $v$ in the descending tree gauge.
Write $A_b$ for its value at $v=0$. Let $Z$ have covariance
$K^0(0)^{-1}$ as in jets §1. Then at the flat coarse array
$$
       M=A_b+\beta^{-1}M_2+E,\quad
       M_2=\tfrac12\mathbb E\ \partial_v^2 A_b(0,0)[Z^2],
       \qquad \|E\|_{\rm root}\le C\beta^{-2}.                      \tag{2}
$$
Use the weighted external norm of jets (3). To see the middle
identity, write $G=g\exp(q)$ at zero tags in jets (1), where
$g$ is scalar and $q$ is the quadratic in jets §3.
At zero the derivative $g'$ is zero separately on each hard
link. Indeed the scalar is invariant under constant conjugation,
and the adjoint three-vector has no invariant linear functional.
Likewise $\mathbb E[Z S_*^{(3)}[Z^3]]=0$ by the same invariance of
$S$ and the covariance. The last two terms of jets (1) cancel
their exterior factors upon division. In the first term only
$q''$ survives at degree two. This proves (2).
The comparison below uses periodic spinors only to compute
this coefficient at zero external momentum.

For that purpose write $M_2^{\mathrm{per}}$ for the middle
expression in (2) with periodic spinors everywhere in $A_b$.
No massless unlifted inverse is used. Both choices have
exponentially summable rows and first mass derivatives,
uniformly for $0\le m\le1$. Moreover, for the shortest-lift
interpolants,
$$
       \|M_2(0)-M_2^{\mathrm{per}}(0)\|\le C e^{-c n}.                \tag{3}
$$
Here and below the argument of a translation-invariant matrix
denotes its Fourier symbol. For details, expand the free $D_m$
and its first two hard derivatives at identity in the local
series of [lift §2](overlap_full_activities_lift_dec24.md).
All its bounds hold for either spin choice. Alternatively,
in the power series in $1-H_{\rm W}^2/256$ keep the unmarked
segments between the at most two derivatives intact.
Each segment of length $j$ has norm at most $(255/256)^j$,
range at most $2j$, and at most $(4j+1)^4$ destinations.
A differentiation of the mass preserves this bound up to
a constant. In the free inverse $L_b^{-1}$ use the analytic
cell symbol of operators §2. Its coefficients and their
first mass derivatives have the same exponential bound in
cell displacement after decreasing the exponent. They give
both inverse matrices by signed or unsigned periodization.

Differentiate the inverse by
$\partial G=-G(\partial L_b)G$ with $G=L_b^{-1}$,
and differentiate once more. The tree gauge has constant
$Q_b$. Each resulting term is a connected chain from one
outgoing slot to the other through the two differentiated
links, with the differentiated factor of order two allowed.
The absolute sums of these chains with an exponential in the
sum of the segment ranges and inverse displacements are
bounded, including the sum over both marks. This follows by
the row bounds above and the fixed number of marked segments,
since each differentiated Wilson factor uses a bounded
neighborhood. Multiplication by the covariance entries costs
at most $768 b^8$ by jets §1, and those entries are identical
for both spin choices. Translate the starting endpoint to the
origin. A chain of total length below $n/3$ in coarse units
including the marked factors has a unique short displacement.
Its spin sign is exactly undone by the shortest-lift sign
in the reading. The remaining chains cost $C e^{-c n}$.
This proves (3) and gives a uniform Lipschitz constant in
$p,m$ for both readings. The real scalar reading follows also
from the spin real structure and the real signs at $p=0$.

## 2. Positive term at the periodic origin

In this section use periodic spinors and $m=0$.
For a coarse vector $x$ put
$z=t_b L_b^{-1}Q_b^Tx$ at the nearby hard array, and write
$A=A_b(v,0)$. The inverse exists in a neighborhood by
operators §2. The identities
$$
       Q_b z=x-c_b A x,\qquad D z=b^{-1}Q_b^T A x
$$
and $\operatorname{Re}D=D^\dagger D$ give
$$
 \operatorname{Re}\langle x,A x\rangle
    =b\,\operatorname{Re}\langle z,Dz\rangle+c_b\|A x\|^2
    =(c_b+1/b)\|A x\|^2 .                                          \tag{4}
$$
Use a constant coarse vector $x$ with value $u/\sqrt{V_b}$
for $u$ in the twelve-dimensional spin-color space.
At zero hard variables $A_b x=0$.
The coefficient of the square of the displacement along $Z$
in (4) yields
$$
 \begin{aligned}
  \langle u,\operatorname{Re}M_2^{\mathrm{per}}(0)u\rangle
    &=(c_b+1/b)\mathbb E\|\partial_v A_b[Z]x\|^2\\
    &\ge\frac{c_b+1/b}{24}
      \sum_{\substack{e,i\\\mathrm{hard\ links\ and\ axes}}}
                          \|(\partial_{e,i}A_b)x\|^2 .
 \end{aligned}                                                       \tag{5}
$$
Indeed the Hessian at identity is the square of the hard curl.
Each face uses four links and each link lies in six faces, so
$K^0(0)\le24\,1$. The indices $i=1,2,3$ in (5) are the unit
quaternion directions.

For a fixed hard link $e$ in direction $\mu$ define the
spin-color matrices
$$
 H_{e,i}(X)=\sum_{Y\ \mathrm{outgoing\ cells}}
                          (\partial_{e,i} A_b)(X,Y).
$$
Let $T_i$ be the adjoint derivative of the unit quaternion
curve in direction $i$, acting on the three color components
by twice the corresponding cross product. We have
$$
       \sum_{X\ \mathrm{outgoing\ cells}} H_{e,i}(X)
                         =\frac1{2b^3}\gamma_\mu T_i .             \tag{6}
$$
In fact between normalized constants $Q_b^T$ gives normalized
fine constants and the two lifted inverses give $t_b^{-1}$
each. The effective derivative acquires the factor
$t_b/(c_b t_b^2)=b$. On fine constants the derivative of the
forward and backward Wilson terms sums to
$\gamma_\mu T_i/N^4$ between normalized vectors. To check the
polar factor, the free Wilson matrix is $-1$ at both ends.
Its first polar derivative in that block is half the difference
of the Wilson derivative and its adjoint, by differentiating
$(W^\dagger W)^{-1/2}$ at the two unit eigenvalues.
The displayed Wilson derivative is already anti-Hermitian,
and the overlap contributes its $1/2$. Multiplication by
$V_b$ proves (6).

The single-mark chain bound of §1 gives constants $C_1,c_1>0$
such that
$$
       \sum_{\substack{X\ \mathrm{outgoing\ cells}\\d(X,e)>L}}
           \|H_{e,i}(X)\|\le C_1 e^{-c_1 L},
$$
with $d$ in coarse cells from the base cell of $e$.
Here one anchors the differentiated local factor and sums
the incoming and outgoing ends using **both** column and
row bounds. Fix an integer $L$ with
$\sqrt3 C_1 e^{-c_1 L}\le1/(\sqrt2 b^3)$.
Since $\sum_{i\ \mathrm{color\ axes}}T_i^\dagger T_i=8\,1$,
the norm of the triple of (6) applied to $u$ is
$\sqrt2\|u\|/b^3$. Restricting the sums to the $L$-ball
leaves at least half that norm. Cauchy–Schwarz in at most
$(2L+1)^4$ cells gives
$$
      \sum_{\substack{X,i\\\mathrm{cells\ and\ color\ axes}}}
                     \|H_{e,i}(X)u\|^2
              \ge\frac{\|u\|^2}{2b^6(2L+1)^4}.
$$
Each hard link contributes this bound divided by $V_b$
in (5). There are $3(b^4-1)V_b$ such links. Therefore
$$
 \operatorname{Re} M_2^{\mathrm{per}}(0)\ge
 \frac{(c_b+1/b)\,3(b^4-1)}{48 b^6(2L+1)^4}1 .                       \tag{7}
$$
Keeping only the matrix element between normalized constants
in (5) would have lost a factor of volume.

## 3. Return to the thermal quadratic

For all $m$ the free $A_b$ satisfies
$$
   c(m+\lambda(p))1\le\operatorname{Re}A_b(p)
               \le C(m+\lambda(p))1,\qquad
   \lambda(p)=\sum_{\mu\ \mathrm{axes}}|e^{\mathrm i p_\mu}-1|^2 .
$$
For the lower bound, use the first equality of (4) with
$D_m$ in place of $D$. Its real part dominates both $m1$
and the forward difference square divided by 28.
Use $x=Q_b z+c_b A_b x$, $\|Q_b\|=1$ and
$\|\nabla Q_b z\|\le b\|\nabla z\|$ by telescoping.
For the upper bound use bounded second derivatives in $p$
and (3) of operators, whose linear term is anti-Hermitian.
Translation through one cell respects the thermal signs, so
(2) is diagonal in the allowed momenta. By (3), (7) and the
uniform Lipschitz estimate, the real part of $M_2(p)$ has
a uniform positive lower bound for $m+|p|$ sufficiently small.
Outside this region $m+\lambda(p)$ is bounded below and
$\|M_2(p)\|$ is bounded. Absorb the error of (2) to get (1).
At the interpolated origin use the exponentially small free
error in operators §2 and $e^{-c n}\le C\beta^{-2}$ on the
sequence. This proves the mass assertion.

Thus zero bare mass does not set the scalar matching
coefficient of the retained quadratic to zero. Equation (4)
already explains the sign of its leading fluctuation term.
No inverse of the interacting two-point function, restoration
of an axial symmetry on the retained variables alone or
physical mass gap follows from this calculation.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
