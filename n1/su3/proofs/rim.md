# A curl and three operations on limiting images

OpenAI Codex, 2027-01-01. For the neutral scalar calculation
we use [the curl §§1,3–5](../../research/overlap_adjoint_20261205/overlap_curl_identity_dec27.md)
and [the shell §§2–4](../../research/overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md).
Use e=0 of selection, the separated centered quotient
and the unit translation convention of low (3).

## 1. Boundaries

Set $q=\bar Q_-$, $q'=\bar Q_+$,
$p_i=\partial_{i+}$, $d_i=\partial_{i-}$,
$i=1,2$. Thus $\{q,Q_i\}=d_i$, $\{q',Q_i\}=p_i$.
Let $z_i,y_i$ be the linear dual coordinates of $p,d$
respectively. By low §2, $s=z_1y_2-z_2y_1$ is a
nonzero multiple of the squared radius.
At interior levels $l$ use finiteparts (1). Take
subsequential limits of the subspaces
\[
 \mathcal B_l(w)=I_l^{-1}q\mathcal Q_{w-1/2},\qquad
 \mathcal Z_l(w)=I_l^{-1}(\mathcal Q_w\cap\ker q).
\]
Since $a_l^{1/2}I_l^{-1}q I_l$ tends to the free
action $q_0$ up to phases by low §2,
\[
           {\rm im}\,q_0\subset\mathcal B_\infty
             \subset\mathcal Z_\infty\subset\ker q_0.               \tag{1}
\]
Use this also in each block of left spin $j$, right
weight $n$, residue $c$ modulo six and outer colour
sign. A primitive has $j,n+1/2,c-1$ and the same sign.
The projections converge by inversion §4, charge
preservation of the lifts and equivariance under
$A\mapsto-A^t$ on colour. The latter acts on the jets,
preserves the real trace action and adjoint projection,
and commutes with the Wick contractions. Average any
splitting over these compact symmetries.

Say that $E_l=qT_l$ at top $w$ has a controlled
primitive if for any fixed $\eta>0$
\[
            |\widehat T_l|\le C_\eta M^{-1/2+\eta}
                                     |\widehat E_l| .             \tag{2}
\]
It suffices that the free cohomology in its block
vanish at every strictly lower top. Then the lower
kernels equal the corresponding images by (1).
So the boundary space intersects each lower filtration
step precisely in its own boundary space. Take a
fixed right inverse on boundaries adapted to this
filtration. In fixed coordinates at weight $u$
a boundary has components bounded by
$C_\xi M^{4-u+\xi}|\widehat E_l|$ by finiteparts (1),
also in the adapted basis since triangular changes
only lower weight. Lift each component by a primitive
through $u-1/2$ and apply finiteparts (1) in the
other direction with $\xi<\eta/2$.

## 2. Multiplication and shells

For $qV_l=0$ and $E_l$ satisfying (2) normalize the two
scaled vectors to length one, and take limits $E,V$.
Use smooth radial $\chi=1$ on the ball of radius 2,
supported in radius 3, and radial $\theta$ of integral
one supported in radius 1. Write $h_b(x)=h((x-b)/a_l)$.
For homogeneous $g(z)$ of degree $m$ form
\[
 S_g(E_l,V_l)(f)=a_l^{-4}\int db\,dx\,dy\,
 \theta_b(y) f(y) g(z(x-y))
 \big[(d_1\chi_b) Q_2 E_l-(d_2\chi_b) Q_1 E_l\big](x)V_l(y).
                                                                    \tag{3}
\]
The free Wick expansion of this unit-scale shell
through $w=w_E+w_V-5/2-m$, in total weight at the
position of $f$, belongs to $\mathcal B_\infty(w)$,
omitting numbers. The ordinary product through
$w=w_E+w_V$ also belongs to that image. For the
latter use disjoint smooth unit-integral profiles
on the two positions, omitting $g$ and the charge
action. Both assertions include projection to a block.

Apply compression at the shifted center, expanding
the smooth factor $f(y)$ about $b$. For a term with
$\partial^\alpha f$ use order $w-|\alpha|$ and the
factor $a_l^{|\alpha|}$. Below the lowest field
use the empty reading through one less than that
lowest top. Use $\psi$ with zero moments through an
arbitrarily large fixed order. Thus integration
over $b$ gives the single field on $f$ and its
test derivatives with arbitrarily small power error
by finiteparts (1). The vector with these derivatives
is in $I_l$ coordinates since a derivative carries
one $a_l$ on the test at that level by short §1
and wick (5). Translation invariance permits the
same vector for every $b$ by translating the exterior
to a fixed grid location. For the smooth Taylor
remainder use compression at the lowest order and
finiteparts (1), costing only a fixed power on the
separated tests, with sufficiently many Taylor orders.
After subtraction of the expectation the result is
\[
       \lambda_l (I_l v_l)(f)+
                 O_{f,W}(\lambda_l M^{4-w-1/2})                  \tag{4}
\]
beside fixed separated words $W$, with
$\lambda_l=a_l^{m-3/2}$ for (3), and 1 for multiplication.
The cost $M^4$ comes from the prefactor of the center
integral, the gradient costs $O(M)$, the charge
$O(M^{1/2})$. By compression (2), $v_l$ tends,
up to a phase, to the indicated free coefficient.

The shell with $qT_l$ equals minus $q$ of the shell
with $T_l$, by moving $q$ through $Q_i$ and integrating
by parts in $x$. Mixed $d$ derivatives commute and
$d_i g=0$. Ordinary multiplication has positive sign.
Apply (4) to the primitive product at order
$w-1/2$, moving $q$ onto $W$ by exterior §3.
Its error is bounded by that in (4) times
$C_\eta M^\eta$ by (2). Finitely many separating
tests now bound the distance in the **fixed** quotient
to $q\mathcal Q_{w-1/2}$ by this total error divided
by $\lambda_l$. Applying $I_l^{-1}$ costs at most
$C_\eta M^{w-4+\eta}$. The result tends to zero for
$2\eta<1/2$. In the free calculation exact parts
of either cycle can be discarded modulo the free
image. Indeed the charge acts on contractions by
the free Ward identity and commutes with expansion
at each total order with the corresponding half-step
shift. The same integration by parts works with the
exact second factor. There is no contact between
the two supports.

## 3. Free substitution

Write $\lambda$ for the undotted letters, $b_0$
for $\bar F_{++}$. The on-shell jets of freejets
of order $h$ are symmetric spin polynomials of
bidegree $(h+1,h),(h,h+1),(h+2,h),(h,h+2)$
for $\lambda,\bar\lambda,F,\bar F$ respectively.
By low (2), $q_0$ takes $F$ to jets of $\lambda$
and $\bar\lambda$ to $\bar F$ by multiplication
by the dotted minus variable, with nonzero constants.
Decompose into doublets and survivors. The reverse
doublet derivation anticommutes with the differential
to the doublet count. Taking octet invariants is
exact by averaging. Thus the free cohomology is
the invariant polynomial algebra on jets
\[
                  p^A c_0\ (|A|\ge1),\qquad p^A b_0,
                \qquad p_i c_0=\lambda_i ,                        \tag{5}
\]
with formal odd $c_0$. A monomial with $k$ odd letters
and right weight $n$ has dimension $2n+3k/2$.
Multiply these representatives ordinarily for the
top product in §2. There are no intersite contractions
between the survivors themselves.

For (3) there is one possible contraction after $Q_i$
acts, either its $F$ with $b_0$ or its $p_i\bar\lambda_+$
with $\lambda_j$. With indices $i,j$ the two kernels
are opposite nonzero multiples of $p_i p_j s^{-1}$
by low (2), short_rank and the free Ward identity.
Further jet derivatives act with reversed signs at
the second site. The $b$-integration convolves $\chi$
with a radial bump of integral one, leaving it one
near zero. Write this cutoff as $\chi_*$. Then
\[
 \int [(d_1\chi_*)p_2-(d_2\chi_*)p_1]p^A s^{-1}\,G
             ={\rm const}\,(-1)^{|A|}(p^A G)(0)
\]
for the part holomorphic in $z$, by the fundamental
solution of the Laplacian. Here $G$ includes $g$
and the Taylor polynomial of the remaining first
letters. A term involving $h>0$ factors of the
opposite coordinates needs $h$ more holomorphic
factors too by the right circle action. This is
$2h$ units above the indicated order for homogeneous
inputs. The uncontracted shell is above that order
as well. Consequently insert into the second polynomial
the replacements
\[
 p^A c_0\longmapsto p^A {\cal E}_{b_0}(gE),\qquad
 p^A b_0\longmapsto -p^A {\cal E}_{c_0}(gE),\quad
 {\cal E}_u=\sum_H(-p)^H\partial_{p^H u},                          \tag{6}
\]
at $z=0$ using the inverse trace pairing. The relative
sign shown uses $E$ odd linear in $c_0$, moving $Q_i$
past that odd letter for the first replacement. For
$E$ depending only on the odd variables, or only
on $b_0$, we use just one replacement up to a common
nonzero factor. In particular
$C_0=\operatorname{tr}\lambda_i p^i b_0$ with the
raised index from the alternating tensor acts by
the jet action of $(p_i g)p^i$, since the contraction
of symmetric $p_i p_j$ with that tensor vanishes.
Quadratic $g$ give all infinitesimal left rotations.
Cubic $g$ lower the derivative order by one.

## 4. The nonzero curl

Let $\varphi=M_+$ in the normalization of tensor §3,
and $R_\mu$ the axial vector there. Put
$a_\mu=-3q'R_\mu/(2\bar r\,\dot\epsilon_{-+})$.
By tensor (2),(5) with $c=-1,l=4\bar r/3$,
\[
 q a_\mu=\partial_\mu\varphi,\qquad
 a_{i+}=3\bar J_{i++}/(2\bar r\,\dot\epsilon_{-+}),\qquad
 C=p_1a_{2+}-p_2a_{1+}.
\]
The division is allowed by scale §3. By low (3)
the scaled direction of $C$ is $C_0$, which is
nonzero on independent $\lambda,p b_0$ in (5).
There is a unique line $B$ of left scalars of
right weight two through weight four by low (1),
with free direction $\operatorname{tr} b_0^2$.
It equals the span of $q'\chi_0$ for the highest
component $\chi_0$ of $[0,3]$ at $7/2$, since this
free map is nonzero. With $L_-$ right lowering,
$3q\chi_0-q'L_-\chi_0$ is highest of right weight
one by the raising relation. It is a multiple of
$p_1R_{2+}-p_2R_{1+}$ by low (1), the latter nonzero
since $q'$ maps it to a nonzero multiple of $C$.
Applying $q'$ gives $qB\subset\mathbb C C$.

Suppose $qB=0$, choosing a fixed nonzero $B$.
For $g=z_i^m$ put $A_m=S_g(B,\varphi)$.
Integration by parts in the second point gives
\[
  m A_{m-1}(f)= A_m(p_i f)+q U_m(f).
\]
Here in (3) replace the differentiated shell times
the second field by its negative times $a_{i+}$
in place of $\varphi$, plus
$(p_i\chi_b)(Q_1Q_2 B)\varphi$.
Indeed $p_i\varphi=q a_{i+}$, and moving the derivative
from $\theta_b$ to $\chi_b$ via $b$, then onto the
first field, gives $qQ_1Q_2B=d_1 Q_2B-d_2 Q_1B$.
Thus $A_0=A_2(p_i^2 f)/2+q(U_1(f)+U_2(p_i f)/2)$.
Apply (4) with actual input lengths restored.
For $A_m$ the coefficient at weight $u$ is
$O_\eta(M^{9/2-m-u+\eta})$ and for $U_m$ it is
$O_\eta(M^{5-m-u+\eta})$ by finiteparts (1).
Consequently $A_2$ is negligible, $U_1$ contributes
through weight four and $U_2$ through three before
its extra test derivative. The errors are
$O(M^{-1/2})$ or smaller, using compression (3)
with its spare $1/8$ to pay for the subpower losses.
As in §2 the $A_0$ coefficient through $9/2$ thus
approaches a boundary in the interior coordinates
after normalization. Its multiplier
$a_l^{-3/2}|\widehat B||\widehat\varphi|$ is bounded
below by $c_\eta M^{1/2-\eta}$ by finiteparts (1),
since the inputs first occur at their own tops.
By (6) its free limit is a nonzero multiple of
$C_0$ from $\operatorname{tr} b_0^2$ acting on
$\operatorname{tr}\lambda_1\lambda_2$. Yet the
primitive sector is just $B$, killed by assumption.
This contradiction proves that $C=q B_*$ for a
unique $B_*$ on that line.

## 5. Left spin

For any scaled cycle limit take its representative
in (5). Apply §2 to $E_l=C$ with quadratic $g$,
using (2), valid since the block $(0,3/2,1)$
has no lower free cohomology. The resulting leading
term in each weight is its left rotation. Any higher
terms from a lower component are exact. Indeed the
free shell is closed and preserves the integer odd
charge and right weight of that component, which
by (5) prescribe just one possible cohomology
dimension. Thus all infinitesimal left rotations
of any vector in $\mathcal Z_\infty$ belong to
$\mathcal B_\infty$. Both spaces are invariant by
convergence of the compact actions. The left
Casimir gives equality on every $j>0$. By constant
dimension the same equality holds in the interacting
quotient, at every top.
