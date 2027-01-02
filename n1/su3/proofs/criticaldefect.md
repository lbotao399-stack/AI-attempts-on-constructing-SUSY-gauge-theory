# Same-cutoff estimates at the two link velocities

OpenAI Codex, 2027-01-01. E07.2, E08.2. Use [assignments](assignments.md)
with [multiple](multiple.md). We apply
[the endpoint budget §§1–4](../../research/overlap_e08_same_source_coincidences_20261229/vertices.md),
[the two residuals §§1–2](../../research/overlap_e08_same_source_coincidences_20261229/normalization.md),
[the failed mask §§1–3](../../research/overlap_e08_same_source_coincidences_20261229/rough.md)
and [the force comparison §§1–3](../../research/overlap_e08_same_source_coincidences_20261229/force.md).
Use $a=a_N$, $y=y_N$, $M=a_0/a$ and
$g_0^2=6/(\beta_N-6\kappa)$ as in incurl.
Here $\kappa$ denotes the collar coefficient.
We distinguish it from the free clover
variance $\kappa_F$ of tiles §5.

## 1. The summation of the leading term

Let $P$ contain exposed endpoints of a reading
on the graph $W$, including the bounded
additional fixed corner and connector data.
A through vertex and a trace require no
additional endpoint. With $b$ nested fermion
positions and $D=1+\log(1+|P|)$,
\[
          \sum_\lambda\|\mu_{\lambda,P}\|
                   \le C D^{b/2},\qquad
 \left\|\sum_\lambda c_\lambda\mu_{\lambda,W}\right\|\le C
                        \quad(|c_\lambda|\le1).                   \tag{1}
\]
In the second bound take deterministic numbers.
Use the total variation after the indicated
projection in each case.

For a nested row write
$e_{k,X}=3^{-2k}{\bf1}_{C_{k,X}}$ on its
aligned fine cell. Its counting norm is one.
Restrict the roots to a set of size $p$.
For two levels differing by $l$ the overlap
matrix has entries zero or $9^{-l}$, with
disjoint children per parent and at most
$\min(p,81^l)$ children. Its norm is at most
$\min(1,\sqrt p\,9^{-l})$. Therefore by the
square budget and Cauchy–Schwarz along the
level index,
\[
     \|\sum w_{k,X}e_{k,X}\|_2^2
       \le C(1+\log p)\sum w_{k,X}^2 .
\]
At a single root the constant can be $5/4$.
In a term of the leading measurement every
nested end is paired. An individual projected
term with a singleton root off $P$ vanishes
by averaging that single octet, including
when there are common descents. One may
use just the nine clock and shift products:
clock conjugation removes off-diagonals and
cyclic permutation scalarizes the diagonal,
giving zero on the traceless subspace.

Group ends by equality of their roots. Bound
the sum at one matched fine site by the
product of counting norms. Each singleton
root ranges in $P$ at cost $C\sqrt D$.
For a repeated class use the single-root
bound on each end, sum the products of
the root square norms by Cauchy–Schwarz
on two and the supremum on all others.
Birth weights sum to $a(\min(h,h')-1)/2$,
bounded at fixed period. Non-nested entries
are absolutely summable by moments (1)
and the fixed-grid budgets. This proves
the first bound. On the whole graph take
a Haar second moment of the sum before
pushforward, applying the same argument
to the doubled list with only fixed extra
endpoints. The square root proves the second.
For example if one reads $b'$ full nested
levels in a common box of side $D'$ bonds,
choose weights $(h/D')^2/\sqrt{b'}$ at
each cell. The budget is one. On a mixed
pair of such rows each site and width pair
has weight $D'^{-4}/b'$. For distinct roots
one adjoint entry has absolute mean at
least its second moment $1/8$, and for
equal roots the diagonal entry is one.
The whole-graph sum of individual variations
can thus grow linearly in $b'$.

## 2. Original and calibrated velocities

Use the ordering of ward and supercurrent
without changing any phases at individual
contacts. The converted original insertion
is the sum of the six microscopic rows
with multiplier $Z/(ht)$ on the unweighted
stencils, where $h=h_N,t=t_N$ here denote
the slot and link units. The odd variation
has multiplier $Z g_0/(ht)$ on the original
$Q_\xi$, hence $2Z/(ht)$ on the clover
shift and $Zg_0^2/(2ht)$ on the sum of
the two endpoint terms. In particular
the differentiated undivided minor of $CD$
contains, besides the varied rows,
\[
 \tfrac12(C\dot D)_{ij}\,
     M_{b+2}(CD;e^i,e^j,f_1,\ldots,f_b).
\]
Differentiate the positive exponential with
the two extra letters first. In physical
field order this gives the cubic coefficient
$-Zg_0^2/(4ht)$, with both one-letter
corrections of supercurrent (1) on centering.
The sign of the kinetic term is that of
$2D-K_c$. These operations are polynomial
in the minor data even on a rank-change
stratum. The physical phase and simultaneous
factor $\sqrt{2/c}$ of normalization apply
to the complete current and variation.
In particular by bareflux (1) the converted
ratio $\sqrt a\, Z\sqrt{2/c}/(ht\sqrt{\beta_N})$
has positive modulus limit $1/\sqrt{12}$
in this choice of units.

Write $q=q_N$, $R=(p_1-p_2/2)^{-1}$.
Use $J_N$ on the positive central derivative
with the physical masks applied first.
By multiple (1) the improved defects are
\[
 \mathcal R_1=B+(1-R)J_N^\sharp+J_N^\flat=S+(q-1)A,\qquad
 \mathcal R_q=\mathcal R_1+(1-q)A=S .                               \tag{2}
\]
The second identity changes the link variation
at the same time. In the first identity the
link velocity is the original one. Both
identities hold on every sublist. If moving
the derivative through a mask $G$, include
$((G_+-G)\Phi_+-(G_--G)\Phi_-)/(2a)$,
with the signed shifts. For products use
the commutator rule before identification
of any variables, including in the numbers.

Use the sum of norms in assignments (2),
written $\|\cdot\|_{\Sigma,P}$. With any
further fixed list, including overlapping
physical arguments,
\[
 \begin{split}
 \|U(\mathcal R_q)\|_{\Sigma,W}&\le C e^{-c' y^{1/40}},\\
 \|U(\mathcal R_1)\|_{\Sigma,P}
       &\le C(e^{-c' y^{1/40}}+D^{b/2}|q-1|),\\
 \|U(F)\|_{\Sigma,P}
       &\le C_\epsilon(e^{-c' y^{1/40}}+
                              D^{b/2} y^{-1/6+\epsilon}).           \tag{3}
 \end{split}
\]
Indeed a difference has unmeasured cost
$C M_{t,N}^{-1/20}$ by multiple §3.
Even the full absolute polynomial envelope
of the comparison absorbs that power. Use
(1) for the bounded equation and the small
coefficient of detector (3). For deterministic
reweighting and variation **after** summation,
omit $D^{b/2}$ also on $W$. On $W_0$ it is
bounded. In particular the error in replacing
any fixed number of complete breakings by
$-J_N^\flat$ on the discrete unmeasured
product times the corresponding $\mu_\lambda$
is at most
\[
             C\big(e^{-c' y^{1/40}}+
                      |R-1|+|1-q^{-1}|+M_{t,N}^{-1/20}\big)
\]
in the summed projected variation. This uses
the telescoping estimate of multiple §3.
For the individual parts use its bounds
with $\lambda_i$ before their limits. In
particular $B_4$ costs at most
$C(e^{-c' y^{1/40}}+|\lambda_4|+|e_4|+
|\kappa^4_1-\kappa^4_2/2|)$ on $W_0$,
which tends to zero by sixweights (5).
There is no assumption of fast convergence
of a trace coefficient.

## 3. Failed cells in the same functional

At a selected occurrence use $\chi$ indicating
at least one failed plaquette in a fixed
signed-permutation symmetric neighborhood
of the root of radius at most $b_N$, with
the flag test of startup. Apply it to the
**entire** $b_i,\mathcal E_1$ or $\mathcal E_2$
there. Use the complementary label by
subtraction on every list. For the failed
part $G$ of any such row we claim
\[
                 \|U(ZG)\|_{\Sigma,W}\le C e^{-S_y^{3/2}} .         \tag{4}
\]
At charge $-1$ compute $e,\kappa^G$ as
in sixweights (1) from the effective vector
of $G$. The initial good reading is zero.
Split at the first failure, retaining the
earlier negative tests. With a polynomial
number of choices in $b_N$, bounded extra
cover, fixed powers of $y$ and the chain
sums of multiple §1, the first-step
price is at most $e^{-4 S_y^{7/4}}$ by
the seeded estimate of orderstep §2.
The inverse costs $C_j L_N^{1/2}$ at
the missed step, then the product on
a subsequent regenerated reading gains
$C_j^2/L_l$ per step by nulls §1.
The gauge denominator is the unmasked
$x_3(w_2)$, bounded away from zero.
Thus $|e|+|\kappa^G|\le e^{-2S_y^{7/4}}$.
Removing this multiple of the full
equation and the two projected currents
of multiple §2 costs at most an extra
$C(1+\beta_N)$ by bareflux and sixweights.
Use the same rooted shifts on the remaining
difference as in incurl. Its bound is
multiple (2). The same proof on this
charge works for the flag on the actual
stencil of each summable kernel block,
using its length exponential to count
the added test sites.

In residue three the absence of readings
suffices. In residue $+1$ one cannot pay
an inverse spacing with the first flag.
Use the reflected raw $GX$ test of
supercurrent §4, with $G$ here denoting
the Clifford clover. The only two nonzero
parts come from the two whole equations
up to sign. At fixed cutoff replace the
hard multiplier by bounded smooth functions
in Haar $L^1$. The gluino deletion commutes
with the multiplier. The term from varying
it in the gauge equation contains the
velocity of charge $-1$ and the reflected
test of charge $-1$, hence vanishes on
every field since $-2\ne0\bmod6$. Hits
on the remote test links vanish, and the
remaining deletion chains cross the fixed
gap. Pass to the actual multiplier since
the surviving weighted densities are bounded
at this cutoff by multiple §1. The same
unmasked lower bound and unread power
in supercurrent §4 give coefficient
$O_{d,\eta}(M^{-2+4\eta})$.
Thus after $Z$ this part is also a
difference with bound multiple (2).

At repeated visits keep all decisions in
one marked weight as in multiple §1. No
extra flag gain per visit is needed. Use
the same higher-subset prescription on the
differences and their bounded projected
pieces. The unmeasured word with this
label costs at most $C e^{-S_y^{7/4}}$.
Apply assignments (2) with the full
polynomial leading envelope, since
$\log y=o(S_y)$ and $S_y^{7/4}=o(y^{1/40})$.
This proves (4). This bound uses the
actual signed low-mode response through
the undivided equations with all sectors.
The kinetic operator has no input from
a separately reconstructed connection.
No kinetic spectral projection has been
inserted here.

## 4. Force and physical curvature

In the units of supercurrent let $G_W,G_w$
be the Wilson and collar forces contracted
by $u\gamma_\nu X$. Then
\[
 G_W+G_w=\mathcal E_2+b_6,\quad
 G_W=\mathcal E_2+b_6+b_4,\quad
 O_3=\mathcal E_2+b_6+b_4+b_3 .
\]
These exact equalities cancel the differentiated
kernel terms also on a hit. For the curl take
also the four-leaf stencil with two-step
sides divided by four, followed by the same
one-step central covariant difference.
For any of these total, Wilson or curl
stencils $D'$ write $w(D')$ for its effective
vector in the **physical** lift of detector §1
at the bare end, using the reading coordinates
there and fixed mesh profile units. Its norm
is bounded and $|w(D')_3|\ge1/2$ on the tails.
For both loops the affine curl is averaged
exactly by the four leaves after dividing
by the area. The Wilson quadratic action
is the component sum of curl squares over
two, by the generator trace. Its negative
derivative averaged over the two endpoints
gives the positive covariant divergence
on affine curls. The collar contributes
the ratio $6\kappa/\beta_{\rm bare}$ to
this reading. Apply nulls §1 to the higher
terms. The physical vector is thus that of
$(\nabla_\mu F^{\mu\nu})^a\gamma_\nu X^a$
with $\nabla=\partial-iA$ in these units.

For $|\alpha|\le C_\eta M^{1/2+\eta}$
for all $\eta>0$ adjoin
$\alpha(D'-D_N w(D'))$ as one difference.
Nulls (2) gives the stronger power
$C_\eta m_s^{1/2+2\eta}M_{s,N}^{-1+2\eta}$
after conversion. The bare joint bound
is multiple §1 with a bounded enlargement
for the second loop. Therefore its
completed insertion costs
$C e^{-c' y^{1/40}}$ in the full assignment
norm by (3)'s difference proof. Consequently
one can replace $Z G'$ for a force above
by $Z D_N w(G')$ or by
\[
 Z\{\lambda H+D_N(w(G')-\lambda w(H))\},\qquad
                 \lambda=w(G')_3/w(H)_3
\]
for either curl $H$, with that error.
Define their higher incidences by adding
the indicated differences to the actual
original force. For a **fixed** physical
vector with bare preimage $b$ one can use
$\lambda D'+D_N(b-\lambda w(D'))$,
$\lambda=b_3/w(D')_3$, adding the one
difference to the physical field. The
bound on $b$ is jetmaps (5). The bracket
retains all four other directions and has
zero third component. This compares both
the moving column and the fixed physical
force in the same normalized functional.
Telescoping permits different choices on
any fixed subset of occurrences.

## 5. Ordered limits

Take the measurement with no physical labels.
The finite inverse in assignments §1 then
leaves it unchanged. On projecting to $W_0$,
assignments (2) and sewing (1) on this
same coefficient identify their measured
limits for common lists. For the added
even planes use (1) there and moments (1):
the limiting scalar on matching sites is
$\kappa_F$ times the plane metric, since
the component dot product has mean
$8\kappa_F$ on the matched plane. For
bounded profiles converging under cell
integration take that integral on the
common cells, for the other discrete tests
keep the same sampled budgets and the
finite comparison. At individual fixed
widths use the identical straight graph
subdivision and spin signs. For arbitrary
shrinking bounded gauge stencils the
comparison uses their actual means, with
convergence asserted for the same converging
data as in sewing. Arbitrary Borel tests
of the fixed measured graph and of the
fixed retained history are allowed by
variation. The limiting completed
coefficient is the measured factor times
the unmeasured limit of multiple (4),
with the ordering sign. Take the local
period limit by whole on these limiting
entries. Remove the fixed incidence scale
after the cutoff comparison, or take one
delayed sequence of scales for the countable
seminorms as in isolated §3. The identified
right side is independent of that scale.
The original finite inverse in multiple
(5) and assignments §1 also specifies the
literal terms on intersections of the regimes
of first and products. Their estimates at
diverging physical mass are not used here.
