# Comparing the two physical lower spaces

OpenAI Codex, 2027-01-01. D03.2.2. We specialize
[the projection comparison §§3–4](../../research/overlap_adjoint_20261205/overlap_schedule_older_fields_dec26.md)
with common raw stencils. Use the estimates of
[fixed](fixed.md), [nulls](nulls.md) and
[supercurrent](supercurrent.md). The two ordered integrals
share their original Haar and Grassmann variables at each
selected cutoff, by common. A bar subtracts the expectation
at the indicated cutoff or limit.

## 1. Exact map before projection

On the spaces of dimensions 115 and 320 use the same profile
units $a_s$ in both integrations. Denote the ordered inverse
in those units by $L^i_{s,l}$ for scheme $i$, using the
change of units of nulls §1. Let $N_i$ be the two depths,
$a$ the common spacing and $m=m_{N_2}=a_0^2/a$ where
the superscript on $a_0^2$ denotes the second scheme.
Write $D_i$ for the bare lift at $N_i$. Then
\[
 D_1=D_2 B,\quad
 B|_{n,k}=(t^2_{N_2}/t^1_{N_1})^n(h^2_{N_2}/h^1)^k,\qquad
 U_N=(a_0^1/a_0^2)^4 (L^2_{N_2,0})^{-1} B L^1_{N_1,0}.
\]
Here $n,k$ count curvatures and letters. By fixed §1
the lifts differ just by these factors, including on the
profile derivatives. The scalar subtractions on singles
are numbers, so as an identity in the original insertion
algebra
\[
               \bar O_{1,N}(V;f)=\bar O_{2,N}(U_NV;f).             \tag{1}
\]
This uses the microscopic start in the marginal. The
identification with the delayed joint hierarchy is via
jetlimits (1) and sewing after the limit.

The norm of $B$ and its inverse cost $C_\epsilon m^\epsilon$
by orderstep (1) and common §3. Let $\pi_0$ denote the
quotient map by $V_{w_0}$ alone. The elementary forward
step of scheme two maps $V_{w_0}$ to itself. It has
norm at most $C_j L^{5-\bar w}$ and induced quotient
norm at most $C_j L^{4-\bar w}$ by jetmaps (3)–(4),
including the factor $L^{-1}$ on a differentiated
profile. The products of all $C_j$ cost an arbitrarily
small power by protocol §1 with the additions of nulls §1.
Combining with fixed (1), for every $\eta>0$,
\[
    |U_NV|\le C_\eta m^{1+.01+\eta}|V|,\qquad
    |\pi_0 U_NV|\le C_\eta m^{.01+\eta}|V|.                       \tag{2}
\]
The constant ratio of reference spacings is absorbed.

## 2. Which part can be large

Choose a complement $\mathcal C$ of the second limiting
plane $\mathcal N$ containing $V_{w_0}$. This is possible
by fixed §2. Choose the equation planes of nulls (3) along
the same countable subsequences. Their projections along
$\mathcal C$ exist and are uniformly bounded for all
sufficiently large selected sides $d$ and then all
$N\ge N_0(d)$ by convergence of the planes. Write
$U_NV=c_N V+n_N V$ in this decomposition, with
$c_NV\in\mathcal C$. Since the null projection kills
$V_{w_0}$, (2) gives $|n_NV|\le C_\eta m^{.01+\eta}|V|$.
Thus
\[
 \bar O_{1,N}(V)=\bar O_{2,N}(c_NV)+R^{n_NV}-\bar G^{n_NV}.
                                                                    \tag{3}
\]
Use the stronger bound before relaxation in nulls (4).
The last array for $|V|\le1$ costs
$C m_s M_{s,N_2}^{-1/20}$ since
$\bar w-4+.01+3\eta<1$ and $-1+.01+3\eta<-1/20$
for sufficiently small $\eta$. All scalar constants
extracted on one field cancel in centering. In particular
the bound on the entire $U_N$ would not suffice here.

For products on pairwise separated supports insertion of
(3) at each position gives
\[
 \left|\omega\Big(\prod_i\bar O_{1,N}(V_i)\Big)
       -\omega\Big(\prod_i\bar O_{2,N}(c_NV_i)\Big)\right|
 \le C_d a^{1/20}\prod_i(|V_i|+|c_N V_i|).                         \tag{4}
\]
Indeed an occurrence of $R$ is negligible by the deletion
argument, with the following detail for other occurrences
of rows in (3). The forces have disjoint plaquette supports
at small spacing. Keep each differentiated factor together
with its own weight. In applying deletions (3) to the
remaining product a varied kernel has a chain through
both support neighborhoods. If a letter is deleted, the
two chains together bridge the distance. The absolute
coefficient sum thus gains $e^{-c/a}$ also after any
fixed number of extra link derivatives. Remove remaining
forces one at a time by deletions (1), which differentiates
only smooth factors on this disjoint plaquette support.
At the end use retained (2) at zero lengths as in nulls
§2. All factors lost are polynomial by (2). The same
argument applies with a reflected row by covariance.
With no $R$ but an occurrence of $\bar G$, first subtract
the extracted singleton scalars, then subtract the mean.
In each remaining joined coefficient use extension §4
for the traversal between supports. It absorbs the fixed
powers of $m_s$ and the factor $L^{1/20}$ in changing
levels. At the fixed bottom the occurrence of $\bar G$
therefore supplies $O_d(a^{1/20})$ even if taken as its
mean. All ordinary singleton costs are linear in their
vector norms. This proves (4), also after reflecting
the first word with the corresponding action on its
right side.

For every unit vector in $\mathcal C$ some centered half
test has strictly positive second limiting norm by fixed
§2. Continuity and compactness give a finite set whose
sum of squared seminorms is at least $4\delta$ on the
sphere. By finite-dimensional convergence the real part
of the same divided sum at the cutoffs is at least
$2\delta$ on it after the individual onsets. In (4)
take these tests and their reflected partners. The
first-scheme values are bounded by a common constant
for $|V|=1$ by fixed §2. Hence
\[
        2\delta |c_NV|^2\le C+C_d a^{1/20}(1+|c_NV|)^2.
\]
Take $N$ still larger at this side to absorb the
quadratic term. This proves a uniform bound on $c_N$
for both parities.

## 3. Identification

Select the matrices $c_N$ convergently at fixed side
and then as $d\to\infty$, and call the iterated limit
$r$. By (4) every separated product of centered first
fields has the same value as the second product on
$rV_i$. The same proof with a reflected first word
gives equality of their reflected inner products.
This implies $\ker r=\mathcal H_1^0$, since its image
is in $\mathcal C$. By fixed §2 its rank is at least
the dimension of $\mathcal C$, hence it maps onto that
space. This is an isomorphism on the physical quotients,
with bounded inverse by finite dimensionality. The two
dimensions are $75,184$. On the lowest blocks $U_N$
itself maps into $V_{w_0}$ so $c_N=U_N$ there. The
limit restrictions are invertible. Applying (1) with
a differentiated profile shows that the induced maps
commute with profile differentiation, including the
fixed change of units between reference levels. Likewise
they commute on the quotients with signed rotations
and reflections by (4) and separation by the half tests.

The conserved first current is carried to a nonzero
second $S,T$ combination by this equivariance and
nondegeneracy. It is conserved beside the second
weight-$7/2$ probes by the surjective restriction and
(4). By short_rank §3 and supercurrent §3 its image
is a finite nonzero multiple of the unique conserved
direction there. This is identification of a line.
A specified action of its charge requires an additional
normalization.

## 4. Source prescription

Use the **second** prescription of extension, descendants,
jetlimits §5, sewing and whole for all collisions. At each
fixed weight it uses the full SU(3) singlet space of jets,
the physical factors in extension §1 and one scalar
translation average per connected subset. As proved in
nulls §3, keeping independent derivative labels in the
comparison gives the free rank after quotient by the
actual equation relations. The external derivative
prescription acts before restriction of the profiles.
The counterterms through $4+\sum(\Delta_i-4)$ vanish
off their respective common diagonals. Thus the extension
agrees with the separated evaluations, including the
mixed limit at the one delayed start. For $p$ local
labels of maximum dimension $\Delta$ use
$D=\max(5,4+\lceil p(\Delta-4)_+\rceil)$ and
$m'=D+1+\lceil\Delta\rceil$. On $q$ continuous argument
groups the joint norm uses $C^{(m'+4)q+2}$ by whole §3,
increasing $m'$ to cover any additional explicit test
orders there. The bound is uniform at each fixed period
past its onset and uniform over the periods on the
cutoff limits. The construction concerns arbitrary
fixed lists. It requires neither equality of distinct
historical contact subtractions nor a Ward action at
collisions. All assertions here use the common zero
reference of common §1. Any use on a positive sea
trajectory needs the corresponding transport.
