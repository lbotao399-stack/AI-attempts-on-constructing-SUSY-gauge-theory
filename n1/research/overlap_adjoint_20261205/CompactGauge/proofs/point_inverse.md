# A single displaced field cancelling all low readings

## Transfer with just one ancestor

Take an interior $q$ of [the short-distance calculation](short.md),
$M=H_q=M_{0,q}$ and its $P_q,Z_q,K$. Work at fixed
upper weights and finite numbers of legs. Use the actual
reference, with a central Wick symbol and its [closed
curvature arguments](mixed_jets.md). The smooth comparison
has first been made as in [the limiting construction](source_limit.md).
At either start take $t>q+2K$ eventually. If there are no
simple factors one may use the same auxiliary scales, with
only the central Wick calculation below.

At level $q$ assign an insertion with all positions in a
fixed ball in $a_q$ units about a site $o$ to root $o$.
Bring its frame too. At cover cost $n$ an old root lies
within $C(1+n)b_q a_q$ of this site. Join the actual
descendant to $o$ by the bounded extension inside this
ball. The root summation costs $C(1+n)^4 b_q^4$, paid
by one spare cover unit and $P_q^C$. Below $q$ assign
each term still internal to this insertion to the
corresponding single ancestor. The actual positions,
links and additional arguments are unchanged. At joins
to external groups keep the full sets of anchors. This
is a choice of the shares in [the connected
calculation](collisions.md), not a claim that the
local fields are supported at a single microscopic site.

Fix one parity and top $w\ge5$ in that parity. Let
$V_v$ be its field readings at weight $v$ with no
external profile arguments, using **all** simple and
central jet variables before imposing equations or total
derivatives. Write $P$ for the readings through $w$
on $V=\bigoplus_{v\le w} V_v$. Omit only the number.
In particular a simple scalar multiplying central
legs is retained. Put $\theta=w+3/4$. Suppose the
nonscalar arrays in the rooted norm satisfy
$$
 G_s=T_sG_{s+1}+B_s,\qquad |G_q|\le b,\qquad
          |B_s|\le b M_{s,q}^{-\theta}\quad (s<q).
$$
Here $T_s$ is the single-child map of [the field
transfer](columns.md) with the open symbol, no child
sum. There exists a linear map $\ell(G)$ to $V$ of
norm at most $P_q^C$ in the indicated input norm such that
$$
 \ell(G)=0\quad\Longrightarrow\quad
       |G_s|\le P_q^C b M_{s,q}^{-\theta}\quad (s\le q).            \tag{1}
$$

Choose $r_*$ so that $J_s\ge w+3$ above and at $r_*$.
Use a simultaneous right inverse $D_q$ of $P$ by
triangular inversion of compact lifts. For
$r_*\le s<q$ put $A_s=P T_sD_{s+1}$ and
$D_s=T_sD_{s+1}A_s^{-1}$. To bound this recursion
subtract the compact lift with the same readings.
The zero piece through $w$ gains $C_j L^{-w-1}$
at $L=L_{s+1},j=J_{s+1}$ by (1) of [the mixed
transfer](mixed_jets.md). Scale each input column
of weight $v$ by $L^v$. The compact part is bounded
by a pre-ratio constant. Its matrix on readings is
triangular up to $C_j/L$, with bounded weight-raising
entries and diagonal (2) there after scaling. Each
spin slot costs at most two in the inverse, and each
central derivative costs at most one. The triangular
inverse thus costs a pre-ratio constant. The zero
part affects this matrix by at most $C_j(1+\|D_{s+1}\|)/L$.
Use the two neighbouring order bounds of the field
transfer, taking the lift constants first and then
the ratios. In particular
$\|A_s^{-1}\|\le L^{w+1/100}$.

Write $c_s=PG_s$, $Q_s=G_s-D_sc_s$ and
$z_s=P(T_sQ_{s+1}+B_s)$. The complement has
multiplier $C'_j L^{-w-1}$, forcing cost
$C'_j b M_{s,q}^{-\theta}$. With
$C'_jL^{-1/4}\le1/2$ this gives
$|Q_s|+|z_s|\le P_q^C b M_{s,q}^{-\theta}$ for $s<q$
in range. Set
$$
 \ell(G)=c_q+
  \sum_{\substack{r_*\le i<q\\\mathrm{levels}}}
                 (A_i\cdots A_{q-1})^{-1}z_i .
$$
The summands cost $P_q^C b M_{i,q}^{-74/100}$.
For $\ell(G)=0$ solve $c_s=A_sc_{s+1}+z_s$ from
$c_{r_*}=0$ to get
$c_s=-\sum_{\substack{r_*\le i<s\\\mathrm{levels}}}
(A_i\cdots A_{s-1})^{-1}z_i$. Factoring out
$M_{s,q}^{-\theta}$ gives the same geometric bound.
Finitely many earlier steps cost a constant. This
proves (1), including when the forcing contains
central contractions between different vertices.

## A right inverse using an actual field

Use a fixed integral-one smooth bump $\psi$ in
$(x-o)/a_q$ coordinates, in any fixed displaced
ball. Let $G^\psi(d)$ be a single localized
insertion from the enlarged one-field coordinates
at $q$ evaluated on this bump, with vector $d\in V$.
Use the [Wick comparison](wick.md) choice $e_q$
with the following extension. In its comparison
stencil at $T=q+2K$ include the given central
derivatives in their physical $a_T$ units.
Order them as one central Wick block. Use
$M_{q,T}^{v-4}$ at weight $v$. For mixed stencils
retain the constant of any simple Wick subtraction
if any central argument remains. Match the projected
readings including profile monomials through $v$
at $q$ by the same triangular solve there, allowing
the pure central columns of [the enlarged system](factors.md).

Specifically, between $T$ and $q$ the open image
of a single symbol has exactly the same central
arguments, with dimensions restored. Testing them
on closed polynomials, the product with a profile
is again a polynomial of the sum of the degrees.
The one-field leading matrix of the Wick proof
therefore has its old diagonal on the simple slots,
the identity on the central slots after converting
derivatives from $\rho_q$ to $a_q$, and only
strictly triangular changes from lower degree
or contractions. No central self edge occurs.
The simple scalar calculation is the same
flat Wick equality including the empty term,
by the conditional covariance identity there.
On a pure central column it is just the original
Riemann sum and the top coefficient of the
translated polynomial. Thus both changes of basis
cost $P_q^C$. The zero-reading estimate for the
difference of the two starts uses (1) of the
mixed transfer times the same $L^4$ child count.
Exactly the geometric sum in the proof of (4)
of the Wick comparison gives input error at $q$
at most $P_q^C L^{-K/20}$ in the total norm
with the spare unit used for regrouping. This
estimate is for a single symbol with its physical
test evaluated. It needs no extension of a bound
for several mutually separated labels to a joint
coincidence.

Take $q'$ latest with $R=M_{q',q}\ge\exp(Z_q^{7/2})$.
It lies in the same window, and
$R\le\exp(2Z_q^{7/2})$, by the delayed bound on $\log L$.
In particular $P_q^C=o(R^\eta)$ and
$R^C=o(M^\eta)$ for every fixed $\eta>0$.
The single-ancestor propagation of the preceding
error to $q'$ costs at most $P_q^C$ by the
positive minimum field weight. Through $q'$ the
flat comparison error has bound
$$
 P_q^{CK} L^{CK}(t_q+e^{-c'_j b_{q-K}})+P_q^C L^{-K/20}
                             =o(R^{-2w}) .
$$
Use each simple copy's $t_q$ and omit that part
in its absence. The proof of (2) of the Wick
calculation applies to these fixed polynomial
forms with central test factors: each uncontracted
central argument is just translated, each
differentiation of its polynomial test costs a
fixed power of $b_s$, and the number of arguments
is fixed. These factors fit in $P_q^{CK}$. For
a pure central term the only error in the open
map is quadrature.

At $q'$ extract the flat polynomial on the
regular germ through the maximum constituent
count in $V$, undo simple Wick ordering, and
test with the polynomial jets in units $a_{q'}$
about the ancestor. Denote this reading by
$\mathcal R$. Its cost is at most $P_q^C$ by
the fixed cover moments, the axial covariance
bound of the Wick proof, and Taylor testing of
the additional arguments. Read only closed
curvature jets, with the original symmetrization
of identical slots. On the flat comparison this
gives
$$
 \begin{aligned}
 \mathcal R G^\psi_{q'}(d)&=
       S\operatorname{diag}(R^{-v})\,\mu_\psi(d)
                         +O(R^{-2w})|d|,\\
 (\mu_\psi(d))_v&=
 \sum_{\substack{\alpha\\\mathrm{Taylor\ multiindices}}}
     \frac{\int y^\alpha\psi(y)\,d^4y}{\alpha!}\,
                              \partial^\alpha d_{v-|\alpha|} .
 \end{aligned}                                                     \tag{2}
$$
Here the derivative is on the linear jets and the
sum stops at the indicated top. The zero moment
is one. To see the order of the matrices in (2),
apply the whole open map to one test polynomial.
Differentiating the principal Fourier phase in
[the one-child formula](columns.md) gives the
value at the actual child point. Differentiating
its amplitude instead drops degree, with universal
coefficients for the grid. Nonprincipal images
vanish to the required order since $J_s>w+2$.
After the leading dilation a loss of degree $k>0$
costs $C'_j M_{q',s+1}^{-k}$ in the units of the
ancestor. Changing the centre at that ancestor
also has bounded displacement in those units.
The number of drops is bounded and the displayed
powers sum geometrically. The central test uses
just polynomial translation. All drops before
testing the displaced bump therefore give on the
dual a unipotent triangular $S$ with
$\|S^{\pm1}\|\le P_q^C$, **after** the diagonal
dilation. The remaining moments about $o$ are
precisely those of $\mu_\psi$, with quadrature
and stencil error $O(P_q^C L^{-2K})$ on these
fixed profiles. The translations preserve closed
polynomials and all the equivariant contractions.
This is the [single-field argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/cluster.md)
with the additional identity times open legs.

Subtract the homogeneous evolution from
$D_q z$, $z=\ell(G^\psi(d))$, using zero forcing.
It has reading $z$ and norm $\le P_q^C|z|$ at $q'$.
Equation (1) bounds what remains by
$P_q^C R^{-\theta}|d|$. Apply $S^{-1}\mathcal R$
first, and only then $\operatorname{diag}(R^v)$.
Since $\mu_\psi$ has bounded triangular inverse,
$$
 |d|\le P_q^C\big(R^w |z|+(R^{-3/4}+R^{-w})|d|\big).
$$
Absorb the last term. Equal finite dimensions
give $\|(\ell G^\psi)^{-1}\|\le P_q^C R^w$.
Consequently any forced sequence above can have
its reading cancelled by subtracting this one
field with coefficient norm at most $C_\eta
M^\eta b$. The forcing on that set is unchanged.
At fixed $q$ the field is a finite combination of
the original enlarged generating labels with the
conversions of [the reference change](short.md).
No new point evaluation of a singular product
has been introduced.
