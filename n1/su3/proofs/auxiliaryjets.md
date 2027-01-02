# Local equation columns for odd as well as even weight differences

OpenAI Codex, 2027-01-01. E15.2. Compare
[the Laplacian columns §§1–2](../../research/overlap_adjoint_20261205/overlap_gap_ward_null_dec27.md).
We use the freedom to specify the **complete source
hierarchy**, including local equation insertions.
The following prescription uses polynomial tests of the
existing microscopic variables in [finite](finite.md).
It extends the named list of independent continuum jet
representatives in short §1 by cutoff insertions whose
separated limit is zero. It does not require an extra
integration variable. We give the precise restriction
back to the jet list in the Ward calculation.

## 1. Why a change is needed

For integer axial count $c$, the lift of inversion on
a monomial of weight $w$ is $i^{2w+c}$ in the convention
of positive chirality count for $\varphi$. Indeed on
$n_\pm$ spinors and $l$ derivatives this is
$(-1)^{n_-+l}$. At fixed residue modulo six this
character can have **either** sign relative to $i^{2w}$.
For example a scalar of six plus letters has weight nine,
neutral residue and positive inversion, like the identity.
There is no argument here permitting only even decreases
in a field contact. Nor does applying one component of
a total derivative give an equivariant scalar injection.
We construct columns for every positive integer increase.
We use the actual weight bound on the incoming list for
every subtraction, including numbers.

## 2. A family in the original cutoff polynomial

Use each $V_b$ of jets §1, in physical units of extension
for the ordinary label $v\in V_b$. For $j=1,2,\ldots$
put $d=b+j$. Fix distinct positive integers $r(b,j)$
on these pairs, e.g. order by $2d$ and then $j$.
At the microscopic end take the **raw** right inverse
$D_N^{(b)}(v)$ of jets §2 in its reading units. Its
radius is bounded in lattice units at fixed $b$ and
the degree in each link and inverse is bounded at
fixed $b$. Use a common bound including all signed
images. For each pair choose an integer $m$ greater
than that radius plus ten. Take the two plaquettes
with base points $x\pm m e_1$ and directions
$(e_2,e_3)$ and $(-e_2,-e_3)$ respectively. Write
$B(P)=|\operatorname{tr}P|^2/9$, $p_N=r(b,j)l_N$,
$l_N=\min(J_N,\lceil\sqrt{\log(2+y_N)}\rceil)$.
At each root use the polynomial
\[
 U_{b,j,N}(v)=m_N^{d-4}D_N^{(b)}(v)
  \operatorname{Av}_{\rm axes}
         \big(B(P_+) B(P_-)\big)^{p_N},\qquad m_N=a_0/a_N .         \tag{1}
\]
The average acts on the pair only. Use the profile
at the root. The plaquettes use the actual links,
including a seam if present. They are center blind,
real, reflection and colour-conjugation invariant
after averaging. This prescription preserves the
residue, all spin indices and the number of slots
in each term of the input stencil. Fixed factors
of the reference length can be used for units.
The extra power of the cutoff is deliberately present
in (1). A bare relabeling of $v$ with an increased
budget would not have this estimate or its independent
microscopic coefficient.

Here is a check of independence modulo ordinary
stencils **before** taking expectations. On any
fixed finite set of pairs and ordinary columns, take
$N$ large. Work with polynomial coefficients of
the centered slots before evaluation of their
Berezin functional. It suffices also to work on
any open link chart since the tests are analytic
polynomials on the connected product of groups.
Take the pair with largest $r$. For a specified root
and one pair of faces use independent left rotations
$\operatorname{diag}(e^{it},1,e^{-it})$ on each of
the eight links. Extract frequency $2p_N$ in modulus
on every link, with signs according to oriented
traversal of the faces. Each edge of one face
admits frequency at most two in $B$. The indicated
joint coefficient of that face power is nonzero,
as seen with all its links initially the identity
from $(1+2\cos\sum\pm t)^2/9$. A smaller pair has
strictly smaller maximum frequency on its marker
links for large $N$, even allowing the fixed degrees
at the central stencil. Ordinary columns have bounded
degree at each fixed weight. At the same maximum
only the same union of two faces can contribute.
Its components determine the two centers, whose
midpoint on the short lift is the root. Reversal
does not change $B$. Hence this reading extracts
a positive multiple of the given central stencil
when the marker links start at identity, with
**all** central links and slots free. Its top reading
recovers $v$. Descend in $r$. This argument also
works modulo any fixed list of ordinary diagonal
counterterm stencils at these weights. It is a
statement of microscopic source independence,
without a lower bound on the extracted Fourier
coefficient. No division by it is used in a norm
estimate. There is no such independence assertion
about the separated continuum fields.

## 3. Construction of a vanishing column

At each pair subtract the entire effective vector
through $d$, including test derivatives, by the
algorithm of nulls §1. In detail start its recursion
on (1), with $c,Q_N,z_i$ computed through $d$,
$r=r_d$, and weight units as there. Set
\[
 G_N=U_{b,j,N}(v)-D_N\left(c+\sum_{r\le i<N}
                                         L^*_{N,i}z_i\right).      \tag{2}
\]
Here $D_N$ without a superscript includes all lower
weights and the profile coordinates. Take $\mathsf n_j(v)$
to be (2) with its own scalar extraction, including
the translation correction below. The subtracted
terms in (2) have bounded link degree at these fixed
weights. All operations can be made on equivariant
components by the signed and charge actions on the
full vectors. The frequency test is unaffected.

For clarity about a growing polynomial degree, on the
real group $0\le B\le1$. On the fixed complex
neighborhoods for path differentiation, a power in
(1) costs at most $C^{p_N}$ by using the inverse
trace in the conjugate factor. Up to $J_N+2$ further
derivatives cost at most
$C^{2p_N+J_N+2}(2p_N+J_N+2)!$ by product differentiation
or Cauchy bounds. For the prescribed $l_N$ the cost
additional to the original factorial can be
taken as $C^{p_N}$ by Cauchy on a fixed smaller
domain, with a change from $C^{J_N}$ to
$(C')^{J_N}$ in the original cost. Thus the
extra factor is $y_N^{o(1)}$ for each fixed pair.
The radii and derivative base constants are
fixed for each input, handled like the original
stencils by the increasing orders.
Failure tests require only the compact
value bound and the extra fixed stencil sites.
These costs are absorbed in the arbitrary losses
in the microscopic estimates. In particular the
price at $N$ is $C_\epsilon m_N^{d-4+\epsilon}$.

The proof of nulls (1)–(4) concerns an arbitrary
single supported input up to this price, before
any use of an equation. With top $d$ the zero
reading gains $L_i^{-(d-3)}$ after the child count,
while its transported subtractions cost at most
$C_{J_i}L_i^{d-4}$. The ratio leaves one power to
sum the geometric tail as in nulls (2). Hence
\[
 |G_s|\le C_\epsilon m_s^{d-4+\epsilon}M_{s,N}^{-1/20}.            \tag{3}
\]
Include every extracted scalar at its extraction
step with the same loss convention. In (2) a stencil
of weight $u$ carries at most $d-u$ derivatives.
All these are local powers of the ultraviolet
cutoff multiplying actual polynomial tests, with
no inverse derivative on a test.

## 4. Products

Allow all finite lists of these columns and the
ordinary full columns, as well as the differences
of multiple (1). In the exponent run extension (1)
on every set meeting a new column, retaining all
old sublists, as in multiple §3. Use the actual
top $d$ in every occurrence of (2). Each partition
of such a set has a part with (3). Thus the proof
of multiple (3) gives precisely that bound at top
$w_I$ on the mixed coefficients, using one gain
per set. It gives a total scalar remainder bounded
by $C\sum_s m_s^{-9/10} M_{s,N}^{-1/20}$ and allows
the uniform mesh of many (6) by jetlimits §5.
Consequently the mixed products go to zero in
the full exterior variation at fixed history level
and period, before the side limit. At list size one
use this scalar subtraction too. The estimates hold
with extra fixed profile derivatives in the input
norm. A zero single limit is independent of the
representative of the other columns.

For measured arguments use assignments (1)–(2).
Only a fixed enlargement of the support of a
physical stencil was made. It is still contained
in the protected physical ball, all direct hits
within the truncated walks are zero by the same
plateau, and the extra polynomial costs of (1)
are subpower in the scale $m_N$ before the long
smoothing estimate. In the signed propagation of
inspection and release only the initial fixed
label constant changes, by at most $y_N^{o(1)}$
for the additional powers. This is absorbed in
the initial losses of (3) and the strict late
inequalities there. No extra run is measured.
The termwise variation estimate of assignments
therefore applies, with limit zero by (3).
For a marked derivative hit (1) includes the two
plaquette derivatives with their actual $p_N$
multipliers. Their support and the bounds of
many §1 and marked §1 hold by the same derivative
estimate. In particular one cannot replace the
new column by zero **before** computing an
incidence. Its completed zero is an equality of
limiting products, as in the terminal identity
of the null-source flow, obtained here by the
explicit vanishing estimate.

We have now specified on the same physical polynomial
functional a list of independent insertions
$v[0]=v,\ v[j]=v+\mathsf n_j(v)$ of top $b+j$
with equal products on forgetting $j$. The change
between this notation and the pair of lists
$v,\mathsf n_j(v)$ is invertible, triangular in
assigned weights with identity diagonal. Insertions
with their **own** derivative declarations first act
on their own tests. The next finite change will
give the differences nonzero numerical contacts.
