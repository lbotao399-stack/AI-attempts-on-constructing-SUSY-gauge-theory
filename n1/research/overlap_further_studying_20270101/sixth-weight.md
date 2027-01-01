# A first-instanton source for the sixth weight and a criterion at every weight

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the selected four-AP physical
hypotheses of [Weight four](weight-four.md) and the filtered
associator of [Filtered multiplication](filtered.md) on the
indicated cuts. Assume the nonzero separated square $\xi$.
Use [Physical §3](../overlap_quantum_supercharge_rigidity_20261229/physical.md)
only through $N=16$. No list ranks at $18$ or $20$ enter the
result. The charge is the actual filtered $q$ throughout.
Write $E$ for its graded cohomology and $d_1$ for the first
drop. Use $S_0$ for the action of the graded mass.

## 1. What the two dimension-eighteen readings decide

Write $C=C_4$, $F=C_6$ and use $W$ for the graded line at
$(N,r)=(16,4)$ as in [Second arrow](second-arrow.md). In $E$ put
\[
                XC=b W,\qquad SF=c W .
\]
These two coefficients can be measured without inserting any
odd partner. Here is a criterion on the physical readings.
\[
 \begin{array}{c|c|c}
  \text{condition}&\text{forced first images}&
            \text{source grades }(N,r)\\ \hline
   b\ne0 & F,\ W & (18,5),\ (20,7)\\
   b=0,\ c=0 & F & (18,5)
 \end{array}                                                       \tag{1}
\]
In particular a surviving $F$, or even one that needs a higher
instanton to remove it, requires $b=0,\ c\ne0$. A single
homogeneous relation $c+\rho b=0$ for any finite complex $\rho$
already suffices for the first image $F$. This conclusion
requires **no decision at weight four**, including in the case
where $C$ survives.

For the proof use closed lifts with $w=3,7,11,15$ respectively
as upper bounds for $S,X,C,F$. Existence for $F$ follows by
filtered elimination since every possible outgoing drop from
$r=2$ would have negative $r$ in the remaining list. A closed
lift for $W$ also exists through dimension eighteen. Its only
possible first target has $(N,r)=(12,1)$ and the others have
negative $r$. Write $\mu$ as juxtaposition with explicit
parentheses. Use the local primitives
\[
          qx=(SS)-\xi,\qquad qw=SX,
          \qquad qY_{\rm sec}=-\xi X
\]
of Weight four §§1–2. Denote the associator primitive on cycles
by $A(a,b,e)$ with $qA=(ab)e-a(be)$. Use a strictly unital
choice.

Take constants $B,D$ with $Bc-Db=0$. Then there is a local $R$
satisfying
\[
                qR=B(SF)-D(XC),\qquad w(R)\le35/2 .                \tag{2}
\]
Indeed the top of the right hand side vanishes in cohomology.
The lower grades of a possible obstruction at left weight six
and the same charge have $N\le12$ and $r\le0$, with no class
there. In particular a lower admixture of $F$ is forbidden by
charge. Use the filtered elimination to solve in the indicated
cut. For $b\ne0$ take $(B,D)=(b,c)$, and for $b=c=0$ take
$(1,0)$.

Form the field
\[
 \begin{split}
 T={}&B\big((xF)-A(S,S,F)\big)- (S R)\\
     &-D\big((w C)-A(S,X,C)\big).
 \end{split}
\]
It satisfies the **full** equation
\[
                 qT=-B\xi F,\qquad w(T)\le41/2 .                  \tag{3}
\]
The first bracket varies to $S(SF)-\xi F$, the last to
$S(XC)$, and the middle term cancels both nested products.
For $b\ne0$ take also $R_X$ of bound $35/2$ with
$qR_X=XC-bW$ by the same argument. Then
\[
         q\big((Y_{\rm sec} C)+\xi R_X\big)=-\xi b W,\qquad
                  w\big((Y_{\rm sec} C)+\xi R_X\big)\le47/2 .      \tag{4}
\]
Both sources have left weight $13/2$. Their upper grades are
$18$ and $20$, respectively. The top classes are closed on
the graded complex and their first images are exactly the
right hand sides of (3),(4) on $E$. In particular the
corresponding symbols cannot be exact when the displayed
coefficient is nonzero. This proves (1) with normalizations
on these constructed sources. It makes no uniqueness claim
about the source spaces. Multiplying (4) by $S$ to try to
obtain (3) would only supply grade $22$ in place of $18$.

When $c\ne0$ and $b\ne0$, the two sources can alternatively
be taken to be the symbol of $T$ and its $S_0$ image. They
have images $-b\xi F$ and $-bc\xi W$ by the chain identity.
In the description of [Mass strings](mass-strings.md)
the column born at $14$ on $F$ has length exactly two:
its first mass image is nonzero and its second vanishes
by (3). If $c=0$ the length is one by (2) with $B=1,D=0$.
The argument refers only to the indicated part of weight
six. It does not require that $F,W$ exhaust this weight.

## 2. Removing the possible lower obstruction at every weight

For the rest of the note suppose the two physical column
comparisons (a),(b) of Physical §1 hold on each fixed cut being
used, with the common ghost grading on the diagonal after free
cancellation. We use the supplied two scales and list action,
without computing a perturbative charge. The conclusion needed
here is
\[
                  E_{N,0}=0\qquad (N>0).                             \tag{5}
\]
The second subscript is ghost number. In particular there is
no requirement that the full list generate at all ghost numbers.

Here is a proof. On $A_N^0$ of Physical, the kernel of the
leading column $\delta$ consists of polynomials in the jets of
the one invariant $B=b\cdot b$. To see this directly use a
truncated two-variable Taylor ring through the largest jet in
question. The coefficients of individual positive ghost jets
in $\delta$ are the infinitesimal positive-degree color changes
of the even jet $b$. Constant color invariance is already
imposed. Thus a kernel polynomial is unchanged under each
exponential of a positive-degree color change, by differentiating
along the exponential. Work over the complex numbers. For
$B(0)\ne0$ any two jets of the same norm series are related by
these changes and a constant rotation. Match the constant
vectors first by an oriented orthogonal frame. At order $i>0$
the difference at each monomial is perpendicular to the common
constant vector by equality of the norms through order $i$.
A skew matrix acting on that vector realizes the difference.
Exponentiate the sum of those matrices times their monomials
to match order $i$ without affecting lower coefficients.

Take null constant vectors $e,f$ with $2e\cdot f=1$. Evaluation
on $e+B f$ is a polynomial in the jets of $B$ and gives the
original invariant on the dense open set just treated. Hence
it gives it identically. Conversely every polynomial in these
jets is invariant, and the section shows their algebraic
independence. The argument respects the grade by taking its
homogeneous component. In this paragraph $b$ is an even jet
letter, unrelated to the product coefficient in §1.

The supplied physical limits of the columns on these polynomials
are independent modulo $\delta A_N^0$ at positive grade. Indeed
restrict to one color axis, writing its even and ghost coordinates
as $\beta,\gamma$. This kills $\delta A_N^0$. The limiting list
action on $B$ there is
\[
             2(\partial_2\beta\,\partial_1\gamma
                      -\partial_1\beta\,\partial_2\gamma)
\]
by Physical (1). It commutes with jet derivatives. For each
$\beta$ with $\beta(0)\ne0$ and nonzero gradient the displayed
first-order operator in $\gamma$ is onto every finite scalar
jet space using positive ghost jets one order higher. In fact
at each order $i$ its new homogeneous term is a nonzero
constant directional derivative on degree $i+1$, onto degree
$i$ by integration along that direction. Solve in increasing
order. The same assertion about the coefficient matrix holds
for odd jets by linearity. The norm jets $\beta^2$ fill the
open set with nonzero constant term and nonzero gradient, by
solving for a truncated square root. Thus a polynomial with
vanishing list variation on this restriction has zero gradient
in all its jet coordinates on an open set. It is constant.
At positive grade this means zero.

Complete the basis of these kernel polynomials by any complement.
For the complement divide the physical images by $s_l$ and
for the moving kernel columns by $\alpha_l$ in Physical (a),(b).
The limits of the two image lists together are independent by
the preceding paragraph, and the inputs tend to a basis.
The actual physical map on grade $N$ out of ghost number zero
is therefore injective at each sufficiently late normalization
level. This proves (5). The unit at $N=0$ was explicitly excluded.

## 3. A subspace of forced first arrows

Write $E^{(i)}_n$ for the space at left weight $n$ and ghost
number $i$, so its grade is $2n+i$. Include all opposite
spins, taking each multiplicity separately. For $n>0$ form
\[
   P_n=\{z\in E^{(2)}_n:\ S_0 z\in X E^{(2)}_{n-2}\}.
\]
Use zero for negative subscripts. Then
\[
 \boxed{\quad P_n\subseteq d_1 E^{(5)}_{n+1/2},\qquad
     S_0P_n\subseteq d_1 E^{(7)}_{n+1/2} .\quad}                     \tag{6}
\]
Both inclusions refer to the first differential itself. In
particular the first rank is at least
\[
 \dim\ker(S_0|_{E^{(2)}_n})
       +\dim(S_0 E^{(2)}_n\cap X E^{(2)}_{n-2}),
\]
and the second at least the intersection dimension. The product
matrices in this test involve even cohomology only.

Indeed each $z$ and each input $a$ of ghost number two admits
a closed lift by finite elimination: every outgoing drop beyond
the diagonal has negative target ghost number. Pick $a$ with
$S_0 z=X a$. Then $S z-X a$ is a cycle with vanishing top
class. Its first possible lower obstruction has ghost number
zero at positive grade $2n$ and is absent by (5). All subsequent
ones have negative ghost number. Consequently there is an $R$
with $qR=S z-X a$ at grade bound $2n+4$.
Use (3) with $B=D=1$, $F$ replaced by $z$, $C$ by $a$.
It gives an odd primitive with variation $-\xi z$ at grade
bound $2n+6$. Projection at that bound proves the first part
of (6). The second follows by mass multiplication, or directly
from $q(Y_{\rm sec}a)=-\xi X a$. One can choose all preimages
linearly on this finite space. No assumptions on the lower
corrections of the odd sources enter the construction.

Thus if the proposed family of graded product identities
$S_0 C_{2i}\in X E^{(2)}_{2i-2}$ holds, the entire positive
bilinear family dies at the **first** drop together with its
mass images. This strengthens the survivor test of
[Tower](tower.md) for this family. We have not proved these
identities on the selected physical trajectory, nor that the
family spans all the positive-weight classes.
