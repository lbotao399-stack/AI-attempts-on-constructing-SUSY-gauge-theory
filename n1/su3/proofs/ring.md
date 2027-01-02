# Three independent boundaries for six gluino letters

OpenAI Codex, 2027-01-01. We prove the neutral scalar
statement for SU(3) with the operators of [rim](rim.md).
For two colours compare [the one quartic direction §5](../../research/overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md).
Here one of the three tests uses *two* outer-odd operators.

## 1. Image dimensions

Use the filtration and the centered quotient of rim.
Our claim is
\[
      qV=0,\quad V\in\mathcal Q_9,\quad (j,n,c)=(0,0,0)
                  \quad\Longrightarrow\quad V\in q\mathcal Q_{17/2}.
                                                                    \tag{1}
\]
The omitted identity is important. Fix a convergent
subsequence of all spaces needed in rim (1).
In the free cohomology write $A=\lambda_1$,
$B=\lambda_2$ as odd traceless matrices,
$b=\bar F_{++}$ and $T_{ij}=p_i\lambda_j=T_{ji}$.
Let $k$ count the odd letters. For a positive
integer $e\le6$ use the chain of sectors indexed by
integers $i$, with
\[
      w=e+i/2,\qquad n=(e-i)/2,\qquad c=i\bmod 6 .
\]
The differential advances one step. By rim (5),
free classes here must have $k\le i$, $k=i\bmod6$.
There are none for $i<0$ or $i>e$, and otherwise
$k=i$ except possibly at $i=e=6$, where $k=0$
would give only the omitted identity. Thus every
free class is homogeneous of weight $w$.

Let $h_i$ be the multiplicities of free classes at a
fixed spin and any fixed colour symmetry, and $b_i$
the extra multiplicities in
$\mathcal B_\infty/{\rm im}\,q_0$.
For $j>0$, rim §5 gives
\[
                     b_i+b_{i+1}=h_i .                             \tag{2}
\]
Indeed the kernel and image agree in the limiting
spaces, so subtract the free rank-nullity identity
from the interacting one, using the identical
ambient dimensions. These are full successive
incoming and outgoing ranks, beginning at zero.

Here are the needed multiplicities before colour
sign projection, starting at $i=0$.
\[
\begin{array}{c|c|l}
e&2j& h_i\\ \hline
3&3&0,0,1,1\\
4&2&0,2,3,2,1\\
5&1&1,3,5,6,4,1\\
6&0&1,3,8,10,5,4,3
\end{array}
\]
For each $a=1,\ldots,6$ the odd generating letters
of degree $a$ have twice left weights $-a,-a+2,\ldots,a$
and the even ones those for $a-2$, empty for $a=1$.
Use all eight adjoint weights $u$ in simple root
coordinates, including both zeros. Multiply
$1+z^a v t^l X^u$ per odd weight and
$(1-z^a t^l X^u)^{-1}$ per even weight.
In degree $z^e v^i$ take the colour constant term
after multiplication by $\prod_{\alpha>0}(1-X^\alpha)$,
then subtract the $t^{2j+2}$ coefficient from
$t^{2j}$. This is the Weyl character rule since
the jet letters are (5) of rim, with $e=2n+k$.
The integer recursions and exterior calculation
are in [ring.py](../checks/ring.py).

## 2. Two even-colour constructions

In the chain $(3,3/2)$, (2) gives an incoming
extra image at $i=3$ spanning the spin of
$X=\operatorname{tr} A^3$, and none at $i=2$,
where the class is the fully symmetric
$\operatorname{tr}\lambda_{(i} T_{jk)}$.
Thus multiplication in rim §2 on two components
of $X$ places the scalar part of
$\operatorname{tr} A^3\,\operatorname{tr} B^3$
in the limit image through nine. Here and below
membership means modulo the free image, which
is already included by rim (1). The controlled
primitive criterion applies at every homogeneous
block used as a first factor because §1 gives
no lower classes there.

At $(4,1)$ the incoming extra space at $i=2$
has multiplicity two in three. Free representatives
are the spin one parts of
\[
   \operatorname{tr}\lambda_i\lambda_j b,\qquad
   \operatorname{tr} T T,\qquad
   \operatorname{tr}\lambda\, p T .
\]
Indeed the symmetric spin indices on the odd pair
give the alternating colour tensor, two $T$'s use
the alternating spin-one product, and the third
uses the contraction between spins $1/2,3/2$.
All are nonzero by independent jet variables.
There is an incoming vector with nonzero first
component. Otherwise the second is in the image.
Apply rim (3) with $C$ first and cubic $g$.
The output at weight four projected on left spin
$3/2$ would have to be an incoming class at $i=2$
of the preceding chain. But the cubic Hamiltonian
acts by
$T_{ij}\mapsto h_{ijm}\lambda^m$ for any symmetric
$h$, fixing the undifferentiated letters at zero
with infinitesimal variation zero. On
$\operatorname{tr} T_{11} T_{12}$ take
$h_{112}=1$ and its permutations, all other entries
zero. Up to sign the result is
$\operatorname{tr}(\lambda_1 T_{12}+\lambda_2 T_{11})$.
Its projection on the symmetric three indices is
nonzero, a contradiction.

Use this incoming vector with its $BBb$ component
as second factor after $X$ in a linear shell.
By rim (6) only the term containing $b$ contributes.
It produces a quartic at $w=6,n=0,c=4$. Take its
scalar part and multiply by the actual closed
$\varphi$ with free direction
$S=\operatorname{tr} AB$. For this second operation
the quartic lies in the limit image, so choose
a sequence of actual boundaries tending to it in
scaled coordinates. Condition (2) of rim holds
here as well, including possible lower charge
$-2$ components, since the lower cohomology of
charge 4 and right weight zero is empty. This
places the second scalar of §4 in the image in (1).

## 3. The outer-odd construction

At $(4,1)$ all of $i=4$ is incoming by (2).
Its highest class is
$E=\operatorname{tr} A^3 B$, nonzero by §4.
It is killed by raising since the trace of $A^4$
is zero by graded cyclicity. Under $-\mathrm{transpose}$
it has negative sign, by reversing the four odd
letters and moving the last one past three.

We need a closed second input at $(5,1/2)$,
$i=3$, of negative colour sign with a term linear
in $b$. In that sign the multiplicities through
$i=3$ are
\[
                         0,\ 1,\ 2,\ 2 .                           \tag{3}
\]
Here are the details. Invariant tensors of degree
two through four are spanned by traces and products
of traces. This follows by writing each argument
in $3\otimes3^*$, extending via traceless projection
and pairing fundamental with dual indices. Balanced
determinant pairs reduce to signed sums of pairings.
At $i=0$ the only possibility is a bilinear in
$b,p b$, which is positive. At $i=1$ the negative
term uses $d\,\lambda b b$, with $d$ the symmetric
octet cubic. At $i=2$ it uses $d\,\lambda T b$
or $d\,\lambda\lambda p b$, once each by spin
addition and the alternating pair in the last.
At $i=3$ the derivative-only negative spinor
has one copy,
\[
        H_l=d_{abc}\lambda^{a,j}T^b_{ij}T^c_{kl}\epsilon^{ik}.
\]
Indeed $d\,\lambda\lambda\,p T$ has spin $3/2$
only, and the two $T$'s in $H$ couple to spin
one. Nonvanishing follows already with one
Cartan direction of nonzero cubic and independent
odd jets. For the other term the possible single
traces at lower weight $-1/2$ on the left have
words $ABB,BAB,BBA$ following $b$. The negative
space uses the sum of the first and last and the
middle, since reversing three odd letters costs
a minus. Double traces are positive. Lowering
to $BBB$ removes one dimension since
$\operatorname{tr} bB^3$ is nonzero. For instance
the alternating product of $E_{12},E_{23},E_{32}$
has a nonzero off-diagonal entry. The remaining
spinor has component
\[
                       V=\operatorname{tr}b(ABB+BBA-2BAB).
\]
Its nonvanishing is checked below. This proves (3).

By (2) exactly one negative spinor is incoming
at $i=3$. It cannot be $H$ alone. Apply the cubic
shell with $C$ again. The variation of the first
$T$ in $H$ vanishes because $h_{ijm}$ is symmetric
in $j,m$ while $d$ is symmetric on the two odd
colours. The variation of the second is a nonzero
multiple of
$d_{abc}(\lambda^a\lambda^c)T^b_{ij}
\epsilon^{ik}\epsilon^{jm} h_{klm}$ with the
first two spinor letters contracted. This has
spin one in the remaining jet polynomial and is
nonzero for suitable $h$ already on that Cartan
direction. It would be incoming at $(4,1)$,
$i=3$, in the negative sector. At $i=2$ of
that chain all three classes of §2 are positive.
Thus there is no such incoming class, by (2).
Consequently the second input can be taken to
be $V$ plus a derivative-only term. In a linear
shell with $E$ first, only $V$ contributes.
The output has weight $6+13/2-5/2-1=9$,
right weight $0+1-1=0$ and residue $4+3-1=0$.
Both colour signs have been used on the same
physical space.

## 4. The minor

Use entries $11,12,13,21,22,23,31,32$ of $A$
then $B$ in that order as exterior generators,
$33=-11-22$ in each. Denote the associated matrix
basis by $e_i$ and the inverse of its trace Gram
matrix by $G^{ij}$. For the linear shells above
take $g=z_1$, and use the representative
\[
    [P,W]=3\sum_{ij}G^{ij}
          (\partial_{A_i}P) W(b=e_j)
\]
with left derivatives. The scalar projection on
weight zero multiplied by a common constant is
$P_0=\prod_{j=1}^3(j(j+1)-L_+L_-)$ since the
maximal spin is three. In order take the three
vectors
\[
      P_0[E,V],\qquad P_0(X\operatorname{tr}B^3),\qquad
      P_0([X,\operatorname{tr}b B^2] S).
\]
In the last row projecting after multiplication
by the scalar gives the same result as keeping
only the quartic scalar first. With bit zero on
$A_{11}$, take exterior masks 1865, 1880, 2827.
The matrix is
\[
 \begin{pmatrix}
 -2016&-6336&-3456\\864&216&1296\\-6480&1296&7776
 \end{pmatrix},\qquad \det=87071293440 .
\]
For a reproduction multiply disjoint masks $u,v$
with sign $(-1)^{\sum_{i\in v}\#\{j\in u:j>i\}}$,
return zero on intersection, and delete the chosen
bit with sign from the preceding bits for a left
derivative. The raising operator replaces $B$ by
$A$ and lowering does the reverse. This also gives
the sign and nonvanishing tests in §3.

By the last line of the character table these
directions exhaust the neutral scalar cohomology
through weight nine. Hence (1) of rim is equality
between the two middle spaces on that block.
Their dimensions are the actual dimensions,
proving (1).

## 5. Three separated mass fields

Fix distinct real $c_1,c_2,c_3$ and take
$\Phi_r(w)=\prod_i\varphi(x+r c_i w)$ on the
Euclidean unit sphere. Its vacuum value is one
constant $\xi$ even for arbitrary three distinct
points. Indeed every derivative on one factor
is a $q$ variation by rim §4, and the other two
are closed. Use exterior §3 and connectedness of
the configuration space. Average the covariant
expansion of finiteparts at order nine in $w$.
Its centered coefficient $D_r$ has the block
of (1). Against all fixed separated words the
error is $O(r^{1/2})$. Moving $q$ to those words
shows $|qD_r|=O(r^{1/2})$ by finite detection.
Project to the kernel along a fixed complement
and apply (1). Thus the averaged local expansion
is
\[
                      \xi\,1+qY_r+O(r^{1/2}),
\]
where $Y_r$ has top $17/2$, left spin zero, right
weight $1/2$ and charge $-1$. Choose the inverse
linearly so its coefficients are continuous for
$r>0$ and of at most power growth at zero. This
is an estimate in the local coefficient space
and beside separated words. The spatial operator
remainder is finiteparts (5) for each spatial
direction **before** Euclidean averaging. We
have yet to determine whether $\xi$ vanishes.
