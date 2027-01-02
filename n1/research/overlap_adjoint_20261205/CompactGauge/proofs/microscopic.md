# Projecting the two microscopic equations together

## The six weighted terms

Take the variation of [the physical action](ward.md) in
one simple ideal. Use the ordered centered $X$ of
[the deletion identities](deletions.md). The direction
$\mathcal X_\nu$ there acts on both oriented link ends.
In this calculation write $a=a_N$, $H_N=a_0/a$,
$t=t_N$, $h=h_N$, $u=1/(ht)$, $\beta=\beta_N$,
$\sigma=g_0^2/2=l/(\beta-2l\kappa)$ on the fitted
zero-mass theory. Use the axis sum and the color metric of
the clover calculation. At the base site $o$ put
$$
\begin{aligned}
 \mathcal E_1&=2uG\cdot DX,\\
 \mathcal E_2&=u\sum_{\substack{\nu\\\mathrm{axes}}}\gamma_\nu
       \big\{(E_\nu+\sigma K_\nu)\cdot X_o
                  -\sigma(\mathcal X_\nu D X)_o\big\},\\
 K_\nu&=\tfrac12\operatorname{Tr}(\mathcal X_\nu D)
                         -\tfrac12 X^TC(\mathcal X_\nu D)X .
\end{aligned}                                                     \tag{1}
$$
In the last term of the second line contract the open
direction index with the output color of the matrix.
Take $S,T$ of [the spinor test](rank.md) with $X$ in
place of $\psi$. Write $\partial^c$ for the physical
centered difference on a profile, and $\partial$ for the
dimensionless centered difference on a lattice entry here.
Use
$$
 O_1=u\partial\cdot S,\quad O_2=u\partial\cdot T,\quad
 O_3=u\sum_{\substack{\mu,\nu\\\mathrm{axes}}}
                  \gamma_\nu(\nabla_\mu F_{\mu\nu})\cdot X .
$$
All raw rows are summed against their profile over sites.
In the next display sum repeated Euclidean axes with the
axis metric. The six entries $b_i$ in order are
$$
 u\left(
 -R_p,\ -R_b,\ \gamma_\nu(\nabla_\mu F_{\mu\nu}-E_\nu^W)\cdot X,\
 -\gamma_\nu E_\nu^w\cdot X,\
 G\cdot(2D-K_c)X,\
 -\sigma\gamma_\nu\{K_\nu\cdot X_o-(\mathcal X_\nu D X)_o\}
 \right),\qquad
 \sum_{\substack{1\le i\le6\\\mathrm{terms}}} b_i
                  =\mathcal E_1-\mathcal E_2-O_1 .                 \tag{2}
$$
Here $K_c=\gamma_\mu\nabla_\mu$, $E^W=-\mathcal X S_W/2$,
$E^w=E-E^W$. The two contractions inside (1) follow by
applying $L$ to the single letter and commuting the original
pair to its left in [the centered formula](deletions.md).
The single-deletion multiplier in the first equation has
even parity. The second has odd parity and its mixed hit
therefore has the minus sign *inside* the parentheses of
(2) there. The term of degree three changes its relative
sign on restoring field order. Indeed the derivative of a
physical minor of degree $r$ contains the ordered moment
of degree $r+2$ on the two new coordinate rows first,
contracted with $C\dot D/2$, plus every derivative of
the original rows. Thus a factor $Z$ on (1) gives
$-Zg_0^2/(4ht)$ in the physical cubic, and the multiplier
on the original variation is $Zg_0/(ht)$. This calculation
also applies to zero minors, before normalization.
Contractions across different centered labels are restored
when converting a literal uncentered word. They never
alter the definition of an internal contraction in (1).

## Five coordinates and the lower field

Use plus output and the untwisted reference, including
all its ranks. The opposite projection uses reflection.
The fixed-end calculation in
[the octet case](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/supercurrent.md)
has to be modified for small axial order. Write the
actual charge as a residue modulo $2h^\vee$, where
$h^\vee$ is the dual Coxeter number of this ideal. Split
off charge $-1$. The other charges are $+1$ and $-3$.
They coincide at $h^\vee=2$. Keep their joint projection
there. The first four terms are purely of charge $-1$.
The other part of the fifth is exactly the other part of
$\mathcal E_1$, that of the sixth is the negative of the
other part of $\mathcal E_2$.

At charge $-1$ the full readings through $9/2$ are $(v;x)$,
two coefficients on $u(S,T)$ on $a\partial_\mu f$
using a smooth derivative, and three on $(O_1,O_2,O_3)$
on $f$. Indeed [the current count](channels.md) gives
two plane orbits on the differentiated slot and on
the gradient of the profile. Bianchi removes the
three-blade on the differentiated curvature. The slot
part of $O_1$ detects a complementary direction and
that of $O_2$ an incident one. $O_3$ has just the
remaining curvature reading. There is no lower field
here. At the other charges the only possible reading
is the $7/2$ field $uY$ with $Y=G\cdot X_+$. It has
no first profile or first slot derivative coupling
to the same spin type. In particular the additional
three-minus contribution at order four gives no new
column. Its bracket spin part is symmetric and
$\langle [1,0],[0,3]\rangle=0$ by the character
calculation in [the line argument](line.md).
The other bracket couplings vanish by the same count.
The symmetric cubic, when available, is odd under
diagram conjugation of the reference. These restrictions
are imposed on the row, never on its spectators.
The single-copy calculation is made before tensoring
and applying the finite projection.

Use these five stencils as the initial right inverse
for the [effective projection](equations.md) in this
block, in $a_s$ profile units. Their leading readings
are exact by evaluating constant and affine curls and
slots and linear profiles. On the lowest two columns
take precisely the original current lift. An extra
weight on zero readings gives $C_j L^{-3/2}$ after
summing the children, with $j=J_{s+1}$ and $L=L_{s+1}$.
In fact the three terms with profile orders zero, one
and remainder cost $L^{-11/2},L^{-1-9/2},L^{-2-7/2}$
before that sum. The leading multiplier on all five
is $L^{-1/2}(t_s/t_{s+1})(h_s/h_{s+1})$. A constant
from translating a linear profile has the lower zero
in that test. The $C_j/L$ contraction of the discarded
part proves the inverse bounds for this right inverse
as for [the ordinary columns](columns.md). Thus for
each $-1$ projection the effective vector differs
from its initial reading by at most $L_N^{-9/10}$
up to fixed constants. Subtraction of its bare lift
leaves the estimate
$$
 |Q_s-D_s r'_s|\le C_\eta H_N^\eta M_{s,N}^{-3/2}                 \tag{3}
$$
in the notation of [the projection](equations.md).
Here $D_s$ is the column map, distinct from the
overlap matrix $D$. In expressions on first derivatives
one can use $a\partial^c f$ in this subtraction. The
change costs $C M_{s,N}^{-3}$ on unit $a_s$ tests with
three derivatives, times $C_\eta H_N^\eta M_{s,N}^{1/2}$
for a current. This is within (3).

Let $w_1,w_2,w^i$ be the effective vectors of the
$-1$ parts of $\mathcal E_1,\mathcal E_2,b_i$.
With $d_N=t+g_0^2 h^2/t+2l\kappa/\beta_{\rm bare}
+L_N^{-9/10}$ they are respectively
$$
 (0;1,0,1)+O(d_N),\qquad (0;0,0,1)+O(d_N),\qquad O(d_N).
$$
Use $2D=i\slashed k+O(|k|^2)$ in momentum $k$ and
the force derivative of [the two rows](deletions.md).
The product difference has a zero on one argument on
these tests. The clover is exact on the linearized affine
curl by centering its four areas. The linear Bianchi
identity and the Wilson first response give the other
zeros, with the displayed finite shift for the collar.
The differentiated-kernel terms obey the indicated
bound by the anchored chains there. In particular the
gauge pivot stays above $1/2$. Put
$$
\begin{aligned}
 q&=x_3(w_1)/x_3(w_2),& w&=w_1-qw_2,&
 p&=(x_1,x_2)(w)-v(w),\\
 e_i&=x_3(w^i)/x_3(w_2),& w'&=w^i-e_iw_2,&
 \kappa^i&=(x_1,x_2)(w')-v(w').
\end{aligned}                                                     \tag{4}
$$
Then $q=1+O(d_N)$, $p=(1,0)+O(d_N)$, $e_i,\kappa^i=O(d_N)$.
The two sums over $i$ are $q-1,p-(1,0)$ respectively,
since $O_1$ is an initial column. Use centered summation
by parts in the original variable with the spin cuts,
before any identifications.

## Suppression of the opposite charge

For the other charges of either equation, project through
$9/2$. On a separate $-3$ use (3) directly. In the part
allowing $Y$, write the equation as $y\,uY$ plus (3).
The raw $7/2$ sum to reference map is
$A_N=a_0^{-4}\mathcal L_{N,0}^{-1}$, restricted to its
multiplicity. All its singular values there and in the
current block are between $c_\eta H_N^{1/2-\eta}$
and $C_\eta H_N^{1/2+\eta}$. This follows by multiplying
the factored one-step matrices of [the columns](columns.md)
with arbitrarily small losses. Use the same lifts at every
cutoff in this statement.

The [reflected separated test](rank.md) for $Y$ has
strictly positive limiting norm on a fixed smooth test.
The one-dimensional change on this type is nonzero
at any fixed large interior level, so choose this test
once. Testing against the reflected raw sum gives
a lower bound $c_\eta H_N^{1-2\eta}$ for the raw
pairing for all large selected sides and their cutoff
tails. The pairing of (3) against that sum costs
$C_{D_0,\eta}H_N^{-1+2\eta}$, by the two singleton
bounds and the exponential traversal between the
supports at each sufficiently fine joining scale.
The whole pairing is exponentially small by the
deletions. Indeed on the reference only the opposite
charge of the **whole** test contributes. It selects
exactly the equation part under consideration. Hence
$$
              |y|\le C_{D_0,\eta}H_N^{-2+4\eta}.                 \tag{5}
$$
After multiplication by any $Z\le C_\eta H_N^{1/2+\eta}$
the removed lowest term costs at most
$C_{D_0,\eta}H_N^{-3/2+5\eta} M_{s,N}^{1/2+\eta}$.
Together with (3) this permits the gain $M_{s,N}^{-1/20}$
in (1) of [the equation estimate](equations.md).
The argument remains valid if one multiplies the whole
equation by the indicator of a failed face in a fixed
signed symmetric set near the root. Smooth this indicator
at fixed cutoff in Haar $L^1$. The spin deletion never
hits it. Its gauge derivative has just the multiplier
$X_-$ on the marked row and the reflected test of
charge $-1$. Their combined charge $-2$ is nonzero
even modulo four. In each index sector of the reference
the ket has character zero modulo $2h^\vee$, hence this
hit vanishes already at fixed links. The other terms
pass to the indicator by the weighted derivative bound.
The same proof works with a finite union of the allowed
local flag predicates. No derivative of the limiting
indicator has been estimated by a supremum.

## A current and a difference

Set $\Lambda_N=|A_Np|$ and $Z=1/(a\Lambda_N)$.
For a current $U$ write $[U](g)=au\sum_{\substack{o\\
\mathrm{sites}}}g(ao)U(o)$ and take
$J_N=Z(p_1[S]+p_2[T])$. Then $Z$ meets the preceding
bound. In the following equalities $D_i$ denotes the
remaining row, with its rooted placements as in (3).
Write $D_*$ for their sum. Equations (2)–(5) give
$$
\begin{aligned}
 b_i(f)&=e_i\mathcal E_2(f)
       -(\kappa^i_1[S]+\kappa^i_2[T])(\partial^c f)+D_i(f),\\
 D_*(f)&=(\mathcal E_1-q\mathcal E_2)(f)
                                   +Z^{-1}J_N(\partial^c f),\\
 |(Z D_i)_s|&\le C_{D_0,\eta} H_s^{1/2+\eta} M_{s,N}^{-1/20}.
\end{aligned}                                                     \tag{6}
$$
For (6) use the **full** rows, adding the other charges
of $b_i-e_i\mathcal E_2$ directly to the difference.
The bounds first hold for the reference arrays. Use
[the lift comparison](sectors.md) on the combined row,
including all its placements, so they pass with winding
errors to each return. This use of (5) requires no charge
projection of an individual test on a twisted return.

Apply the separated equations to (6) with the signed
test derivative. The unit reference direction
$A_Np/\Lambda_N$ has zero limiting divergence by (3)–(5).
It lies on the nonzero unique [conserved line](line.md).
One may select its real orientation on a subsequence
and apply the fixed sign taking it to $J^0$ to all
occurrences and variations. The physical factor on
that signed line is $\sqrt{2/c}$ there. Conversion
from $\partial^c f$ to $\partial f$ in a bounded
reference current costs $C a^2$ in three extra smooth
derivatives. At no point has a small coefficient of
$[T]$ been used as an estimate on the normalized trace.
