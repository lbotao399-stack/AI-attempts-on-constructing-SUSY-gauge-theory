# The momentum identified by the local stress tensor

## The mixed current contact

Use the physical rows of [the charge graphs](charge_graphs.md)
and the same $h_R=\eta_R\otimes\chi_R$ in the two
localized rows of [the compact time test](time_test.md).
Write $X_\alpha,\bar X_{\dot\beta}$ for them and
$T,\widetilde T,\Theta,C^1,C^3$ as in
[the stress prescription](stress_contacts.md).
On $\mathcal D_\infty$ the two single variations give
$$
 \begin{aligned}
 \{\overline{\mathcal Q}_{\dot\beta},X_\alpha\}
            &=2t^\nu_{\alpha\dot\beta}T_{4\nu}(h_R),\\
 \{\mathcal Q_\alpha,\bar X_{\dot\beta}\}
            &=2t^\nu_{\alpha\dot\beta}\widetilde T_{4\nu}(h_R),\\
 \{\overline{\mathcal Q}_{\dot\beta},X_\alpha\}
       +\{\mathcal Q_\alpha,\bar X_{\dot\beta}\}
            &=4t^\nu_{\alpha\dot\beta}
                          (\Theta_{4\nu}+C^3_{4\nu}/4)(h_R).
 \end{aligned}                                                     \tag{1}
$$
The factor two is the product of the two physical
factors $\sqrt2$. The first curl cancels before the
spatial limit. The same formula holds with each outer
row localized on a sufficiently large plateau about
the inner support by (3) of [the local identity](local_charges.md).

For a compact local vector the left side of the
last line tends in every fixed energy graph norm to
twice the global bracket. Use (7) of the time proof
on that vector and on its two global images, with
one extra energy power for a row on the left.
The enclosing actions on the original completed
words give (3) of [the nested calculation](plateaux.md),
and their physical realizations are the charge limits.
The value is consequently
$$
         -4\left(t^4_{\alpha\dot\beta}H+
          i\sum_{\substack{1\le j\le3\\\mathrm{spatial\ axes}}}
                       t^j_{\alpha\dot\beta}P_j\right) .
$$
This calculation uses $-H,-iP_j$ from Euclidean
translations independently of integrating $\Theta$.
Both $C^1_{4\nu}$ and $C^3_{4\nu}$ use only spatial
derivatives, since the time derivatives cancel in
$C^1_{44}$. They commute with every fixed local word
after integration by parts for large radius. On the
vacuum their derivative kills the zero atom. By the
even part of (6) of the time proof with one field
derivative the bound at each graph order is
$C R^3 R^{-2q}$. Thus both curls vanish on the
local core. The orthonormal spin sum of
$\overline{t^\rho_{\alpha\dot\beta}}t^\nu_{\alpha\dot\beta}$
is $2\delta^{\rho\nu}$, so (1) gives
$$
             -\Theta_{44}(h_R)\longrightarrow H,\qquad
              i\Theta_{4j}(h_R)\longrightarrow P_j .              \tag{2}
$$
The limits on this core close to the original
generators. For a vector in the domain of any real
linear combination of them smooth first with heat
in the graph of that combination. The energy graph
core then suffices by the cone. A constant added to
the first component of the stress would give
$R^3\int\chi$ times that constant on the vacuum
and is excluded also by (2).

## A positive density with a double zero

For a [real smearing check](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/real.md)
take either physical odd component $J_4$ and a real
product unit-integral bump $f=f_0\otimes f_1$ as in
(1) of the time proof. Put $A=J_4(f)$. As there
$$
          K(y)=\langle\Omega,\{A^*,A(0,y)\}\Omega\rangle
$$
is compactly supported and is the spatial Fourier
transform of a positive finite measure. Its density
is smooth with bounded derivatives. The density
vanishes at zero. Indeed integrate $K$ with a
cutoff equal to one on its support. The translated
test becomes $f_0\otimes(\chi_R*f_1)$, still a
unit plateau after decreasing its inner radius by
the fixed bump support. The interior relation
replaces the anticommutator by the global one
against $A^*$, whose vacuum value vanishes by
the two adjoint identities. Thus $\int K=0$.
Positivity gives zero first derivative at this
minimum, hence a density bound $C|k|^2$ on the
unit ball. Each positive marginal is bounded by
the same function. Removing the bump on the cone
slice by $|\widehat f|\ge1/2$ yields
$$
                   \mu_{J_4}(0<E\le d)\le C d^5
                           \quad(0<d\le1).                         \tag{3}
$$

This also yields weak convergence of the odd charges
between local vectors at **fixed real** unit time
smearing, including the actual adjoints. Keep that
time smearing in $A$ instead of $f_0$ and divide out
only the spatial bump near zero. The spatial marginal
of the time-smeared component has the same double zero.
Thus on $R|k|\le1$ and on $2^{j-1}<R|k|\le2^j$ nearby,
its localized vacuum norm is at most
$C_L R^{1/2}2^{-Lj}$ for arbitrary $L$, with $j=0$
on the ball, by spatial Fourier decay. A fixed odd
local word $B$ has projected vacuum norm at most
$C_B(2^j/R)^{3/2}$ there by the compact support of its
own translated anticommutator. Outside the fixed
neighbourhood the spatial Fourier factor gives any
inverse power against the polynomial measure with
the time test. Summing the products gives $C_B/R$
on the pairing. Even words pair to zero. Moving the
fixed local factors in (7) of the time proof to
the other side proves the weak statement. Strong
convergence in that proof uses its specified varying
profile.

## Real stress averages

Apply each line of (1) separately to the vacuum
with the fixed bump $f$. The rightmost global row
annihilates the vacuum. Restricted to the joint
slice $0<E\le d$ its squared norm as a left
factor is at most $4d$ by (1) of the graph proof.
Thus (3) gives $C d^6$ for both $T_{4\nu}$ and
$\widetilde T_{4\nu}$ by spinor inversion and
removing the bump. A fixed boost maps this slice
inside that with upper energy $e^{|\beta|}d$.
Its second vector matrix is invertible. The time
axis and its images under three nonzero coordinate
boosts span the complexified vector space. Covariance
therefore gives the same bound on every component.
Increase the constant on the remaining fixed
compact energy range. All these fields have zero
vacuum value. Since $T-\widetilde T=C^1$ with
trace $-3\partial\cdot R^{\rm ax}$, all derivatives
$\partial_\nu R_\mu^{\rm ax}$ and hence $C^3,\Theta$
also obey that bound componentwise.

Use real $\eta$ smooth with integral one supported
in $(-1/4,1/4)$, the real $\chi$ of the local proof,
and in this paragraph set
$$
 h_R(t,y)=R^{-1}\eta(t/R)\chi(y/R),\qquad
 h^{[n]}=\frac1n\sum_{\substack{n<j\le2n\\\mathrm{dyadic\ scales}}}
                                               h_{2^j}.
$$
For any of these tensor components $V$ and fixed
energy order $l$, write $v_R=D^l V(h_R)\Omega$.
For $1\le R\le S$,
$$
 |\langle v_R,v_S\rangle|
  \le C_L R^3 S^3
         \int (1+E)^{2l}(1+SE)^{-L}\,d\mu_V
                        \le C (R/S)^3 .                            \tag{4}
$$
Use $C S^{-6}$ below $1/S$, sum the upper dyadic
shells through one with $L>6$, then use polynomial
growth taking $L$ sufficiently large. At consecutive
dyadic scales a row of strictly preceding cross
terms costs at most $C/7$. Hence
$$
              \|D^l V(h^{[n]})\Omega\|^2\le \frac{9 C}{7 n}.
$$
The [Lean sum estimate](../lean/Averages.lean)
uses only the real parts in (4).

For a fixed local $B$ both improvements with first
index four are exterior spatial derivatives for
each large dyadic term, since the time width is
less than $R/4$. Their commutators vanish. For
$\Theta_{4\nu}$ take the ordinary commutator of
the last line of (1) with $B$. Graded Jacobi and
the interior rule on $B$ and its two single variations
replace both localized rows by global ones **in
the commutator**. Projecting as in (2) gives exactly
the commutator with $H$ or $P_j$ after the indicated
factors. Moving $B$ to the vacuum side now gives
(2) in all graph orders also for these real averages,
with error $C_{B,l}n^{-1/2}$. The two improvements
tend to zero by the same argument.

The real operators on the left of (2) for these
averages are symmetric by reflection, with the
factor $i$ on the time-space component. Put
$e^{-u_n H}$ on both sides, $u_n=2^{-10n}$.
The resulting operators are bounded self-adjoint.
On each fixed smooth vector the change in each
fixed graph order is at most $C 2^{6n}u_n$:
use $\|(1-e^{-uH})v\|\le u\|Hv\|$ and the field
estimate at one higher order, since the integrated
test norms and time derivatives grow at most as
$2^{6n}$. Every real linear combination therefore
converges in strong resolvent sense. For its limiting
generator $G$ and $z\notin\mathbb R$ subtract the
resolvents on $(G-z)v$ for local $v$, and use the
common bound $|\Im z|^{-1}$ on this dense range.
This identifies the stress operators on the same
untruncated representation with the scalar already
fixed by the physical pressure.
