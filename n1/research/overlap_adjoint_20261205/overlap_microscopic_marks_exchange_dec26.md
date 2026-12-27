# The original inverse-Hessian exchange in every classical gluino degree

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **b62ef8e5cb30162575d963b79cdc50c22c298c0d**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Proposition 118.6 and Lemma 118.7, pp. 954–955,
with the following adjoint inputs on their stated hypotheses.
The finite source identities below involve only the positive
quadratic exponent, the charge and adjoint symmetries and
the original block. They apply unchanged to the four-axis
spin choice in Joint.

* [Original currents (1)–(3)](ward20_current_and_defect.md)
  **b329e53892664337843c780a5750c964309e57af**.
* [Two-current (3), (9)–(19)](double_current_legendre_contacts_dec08.md)
  **b7e0a3ef6ad909ba5007fa9b676501a9a087f98a**.
* [Amputation (1)–(13)](full_source_legendre_axial_dec07.md)
  **6bf054b919411cb4bde43e428df8ca2a752c26c7**.
* [Marked (1)–(10)](overlap_marked_identity_dec26.md)
  **42e7bd87deb31f5a72dc61563e70c0e81b69614a**.
* [Blocking §§1–3](uv20_exact_blocking.md)
  **f1c9be16f985bef85869c7c86f04981537aa3ca4**.
* [Insertions (1)–(2)](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.
* [Paired (1)–(5)](overlap_microscopic_marks_paired_dec26.md)
  **ab01574607e252b655977924dda45d43c00c6ace**.
* [Paths (1)–(4)](overlap_microscopic_marks_paths_dec26.md)
  **81a2c532adc7f1fc7f9876c390b4c3911c732cd9**.
* [Passage (1)–(7)](overlap_microscopic_marks_passage_dec26.md)
  **a77fcfe5a7fd0940fa4e20453389234f87b0aa31**.
* [Growing groups (1)–(6)](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Graph (1)–(4)](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Auxiliary (1)–(5)](overlap_microscopic_marks_auxiliary_dec26.md)
  **b2eb6e8d4745de6cc28f2c7686f3659e166df2ad**.
* [Variation (1), (7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Contacts (1)](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Joint §§1–3](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume §§1–3](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Line §§1–3](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.

## 1. Which term is estimated

In the massless SU(2) adjoint overlap theory of Joint
use periodic links, antiperiodic spin on all axes,
trivial center background and **all** original
Pfaffian minors with the same vacuum denominator.
Fix the period $d$, observing level $s$ and a
positive physical width $u$ of Joint. Write
$a=a_N$, $b=u/a$ and use all $12(d/u)^4$
coordinates of the noisy $\chi_b$ of Blocking,
in the units of Marked §1. Include any bounded
real Borel gauge tests $h_i$ on the measured
graph and auxiliary arguments of Graph. The
tilt is $\exp(g\cdot h)$ with real $|g_i|\le T$.
Estimates include every fixed number of
derivatives in $g$. They are uniform in the
parameters on this box with fixed test bounds.
The estimates at a common cutoff allow the
growing graph of Graph. Every assertion of
convergence below uses the fixed graph $W_0$
and fixed tests of Graph §4.

Use the original odd sources $\eta$ on
$\chi_b$. Denote the expectation at these
sources and zero marks by $\langle\,\cdot\,\rangle$.
Use the logarithm $W$, classical odd field
$\varphi=\partial^L_\eta W$ and inverse
$\eta(g,\varphi)$ of Marked (3) at zero
marks. For two odd current marks with
singleton insertions $O_1,O_2$ put
$$
 \mathcal X=
 \left[
      (\partial^L_\eta\langle O_1\rangle)^T
       (\partial^L_\eta\varphi)^{-1}
      \partial^L_\eta\langle O_2\rangle
 \right]_{\eta=\eta(g,\varphi)} .                                   \tag{1}
$$
This is the positive-sign exchange in
Two-current (12) and Marked (4), with
Jacobian row $k$, column $j$ equal to
$\partial^L_{\eta_j}\varphi_k$.
For a polynomial use $[\,\cdot\,]_k$
for its homogeneous part of degree $k$
in the indicated odd field. Use the
coefficient Hilbert norm, or the equivalent
norm on derivatives at zero at this fixed
dimension and order.

Take each current **independently** from
the following list at the microscopic
level $N$.

* Any single row of Paired §1. This includes
  the physically normalized currents of Line
  and the smeared bare row of Insertions (1).
* Any component $S_\nu(v)$ of Original currents
  (1) at one microscopic site $v$, in the
  original lattice units. The bound is uniform
  in that site. This second statement has no
  multiplicative power of $1/a$ for changing
  to a point field in continuum units.

The two supports may be identical. For every
$\epsilon>0$ we prove for the actual noisy
block and every even $k\ge0$
$$
 \boxed{\displaystyle
    \|[\mathcal X]_k\|_\varphi
                \le C_{\epsilon,k} a^{3+k/2-\epsilon}.}             \tag{2}
$$
All odd degrees vanish. With gauge-invariant
$h_i$, degrees zero and two vanish exactly,
and in the full terminal tensor norms of
Two-current (14a)–(15)
$$
 \boxed{\displaystyle
  \|\partial_\eta^{L,3}\langle O_i\rangle|_{\eta=0}\|_2
          \le C_\epsilon a^{5/2-\epsilon},\qquad
  \|\partial_\varphi^{L,4}\mathcal X|_{\varphi=0}\|_2
          \le C_\epsilon' a^{5-\epsilon}.}                         \tag{3}
$$
The constant here can depend on $d,u,s,T$.
The term estimated in (2) is independent of
the choice of the two-label counterterm.
The connected two-current term in the same
formula needs a separate estimate.

## 2. Source degrees before the inverse

Remove the block noise at this one width from
the **source polynomial** by taking out the
factor
$$
           \exp(c_b\eta^T C^{-1}\eta/2),
                  \qquad c_b=(1-1/b)/2,
$$
where $C$ is the original charge matrix.
This factor is independent of the links and
all marks at $N$. In the remaining numerator
keep the entire fine contact. It contains
the ordinary mean $b^{-1/2}Q_b\lambda$.
There are no equation or auxiliary fermion
sources in (1).

We can keep finitely many distinct odd
marks simultaneously, provided the smeared
currents in this **one numerator** are
pairwise separated as in Paired. The
point currents need no separation even
from these rows. Use the ordinary marked
exponential of the singleton insertions,
with all original contacts. Write $U$ for
this polynomial without the noise, divided
by the original untilted vacuum. A coefficient
on a sublist of marks with ordinary degree
$k$ vanishes unless the sum of $k$ and the
number of marks is even. On every nonzero
coefficient we claim
$$
 \boxed{\displaystyle
   \|[U]_k\|_\eta\le C_{\epsilon,k}
      a^{k/2+\mathbf1_{\{k\ {\rm odd}\}}-\epsilon}.}              \tag{4}
$$
The bound includes the empty list, and
will be used separately on the two singletons
of (1).

**Choice of stretch.** In Paths use a fixed
$0<\gamma<1/20$ and
$D_*=\lceil a^{-\gamma}\rceil$, with
$H=\lfloor a^{-\gamma/3}\rfloor$
in Passage. We verify that the arbitrary
power there still holds. The only growing
group choice is the first row of Growing
groups (1). At scales past $cH$ its summed
hit argument there uses
$C y^{2+\theta}(cH)^{-\lambda}$, with
$\theta=3-2\cdot10^{-9}$ and
$\lambda=3-10^{-9}$, which tends to zero.
The separated cutoff $y$ for the short
lengths there is still smaller than $H$.
The error of Growing groups (5) is bounded
by an exponential with exponent
$-cH+C(1+y^2)\log(2+y^2+y)$. This pays
even the simultaneous event penalty there
since $S_N^{3/2}<y$ eventually. All fixed
first windows and the $y^{1/32}$ balls
fit. In Passage §3 the segment and reserve
count multiplied by $H$ plus the total
length of the segments is less than
$D_*/2$ eventually, since the counts and
segment lengths are at most powers of $y$
and $\log(1/a)$ is linear in $y$ up to a
constant. The chosen $b'$ and $R$ of
Passage (4), the exclusions of finitely
many windows of radius $100H$ and all
bounds (5)–(7) there are unchanged.
This proves Passage (1) for the indicated
$\gamma$, without a new choice of trajectory.

**Fine pairs and sites.** Expand using
Insertions (2) on the ordinary mean and
the original current rows. Each fine
pair of ordinary means costs $1/b=a/u$
by coisometry. Each remaining elementary
slot has one path and site factor
$b^{-5/2}=a^{5/2}u^{-5/2}$. A site
selected in its fine pairing with a
current has also the clover coefficient
at that site, bounded by $C_\delta a^{1/2-\delta}$
for a smeared current and a constant
for a point current. The latter selection
restricts the endpoint to that point.
A pairing of two point currents or of
a point current with a smeared one uses
a fixed site. Two distinct smeared
currents cannot pair here. Thus all
other fine contact factors cost at most
$C_\delta a^{-\delta}$ for any $\delta>0$.
At fixed endpoints the unresolved
point letters are unscaled coordinates
with compact clover factors, so Paired
(1) bounds the remaining coefficient
with all unpaired smeared rows by the
same type of loss. This proves the first
property of Paths §3. Expanding the
unpaired rows absolutely instead gives
its second property, since each site
choice has only boundedly many microscopic
arguments and each smeared site sum costs
at most a fixed power of $1/a$. The
bounded gauge tests and their derivatives
are functions of the arguments retained
in Graph. They require no differentiability
in any link.

Suppose $m$ paths remain after the fine
ordinary pairs are taken out. Use the
available path argument of Paths §3 for
any prescribed positive power, including
all the site sums as there. On the other
configurations keep all $m$ weights
$a^{5/2}$. The exponent from each deleted
vertex of Paths §2 is at least $3/2-3\gamma$.
A cycle of length $l\ge2$ gives at least
$5l/2-4-4\gamma(l-1)$. Subtracting
$1/2$ per vertex leaves, before the
losses in $\gamma$,
$$
             1\quad\text{per deletion},\qquad
             2l-4\quad\text{per cycle}.
$$
For odd $m$ one must have a deletion
or an odd cycle, so there is at least
one extra power. The total loss does
not exceed $4m\gamma$ apart from a fixed
polynomial in $1+y$ and the arbitrarily
small losses in Paired and the site
coefficients. The $(k-m)/2$ ordinary pairs
restore $a^{(k-m)/2}$. Take
$4m\gamma<\epsilon/3$ and use the remaining
allowance for the other factors. This proves
(4), also for $m=0$ using just Paired.
No continuum extrapolation of the point
operator was used.

## 3. Noisy inverse and the two independent marks

The empty coefficient of $U$ at zero sources
and marks is at least
$\exp(-T\sum_{\substack{i\\\mathrm{gauge\ labels}}}\|h_i\|_\infty)$.
This uses the nonnegative original vacuum
and the probability kernels of the auxiliary
draws. All coefficients of derivatives of
that scalar in $g$ are bounded as well.
In finite sums and products of coefficients
of (4) the powers of $a$ add with arbitrarily
small total loss. The sum of the parity
indicators is at least the indicator for
the total degree. Thus logarithms after
removing the scalar and reciprocals preserve
(4), by the finite nilpotent expansions.
This argument includes real gauge derivatives
by the product and inverse rules.

At zero marks the logarithm $W$ has its
exact quadratic noise plus a polynomial
whose degree $k\ge2$ costs
$C_{\epsilon,k}a^{k/2-\epsilon}$.
For each current the noise cancels in its
expectation. The odd parts of that expectation
have cost $C_{\epsilon,k}a^{k/2+1-\epsilon}$
by (4). Consequently with $H=\partial_\eta^L\varphi$
now denoting the source Jacobian, for even
degrees $j$ we have the bounds
$$
 \begin{aligned}
 [H]_0&=G_b(g) C^{-1},\qquad
        \|[H]_0^{-1}\|\le 2b/(b+1),\\
 \|[H]_j\|+\|[H^{-1}]_j\|
              &\le C_{\epsilon,j} a^{j/2+1-\epsilon}
                            &&(j\ge2),\\
 \|[\partial_\eta^L\langle O_i\rangle]_j\|
              &\le C_{\epsilon,j} a^{j/2+3/2-\epsilon}
                            &&(j\ge0).
 \end{aligned}                                                      \tag{5}
$$
The first bound is Amputation (7)–(9).
The circle identity is at the original
links and the tilt is positive, so the
same argument applies to the auxiliary
history and noninvariant $h_i$. The quadratic
body differs from $C^{-1}/2$ by
$O_\epsilon(a^{1-\epsilon})$ including
the $1/b$ noise difference. Its inverse
is bounded also after every fixed number
of gauge derivatives, using the inverse
rule. The positive degrees of $H^{-1}$
in (5) follow by expanding about that
body. Each such term has at least one
positive-degree factor of $H$.

In the inverse source $\eta(g,\varphi)$
the linear term is bounded and at odd
degree $k\ge3$ the bound is
$C_{\epsilon,k}a^{(k+1)/2-\epsilon}$.
In fact a nonlinear term of the direct
map at degree $j\ge3$ has exponent
$(j+1)/2$ before arbitrarily small losses.
Insert terms of odd degrees $k_i$ adding
to $k$, for the $j$ positions. The
additional exponent is at least
$$
       \sum_{\substack{1\le i\le j\\\mathrm{positions}}}
                        (k_i-1)/2=(k-j)/2 ,
$$
including the linear terms. Multiply by
the degree-zero inverse to solve at $k$.
This proves the assertion by induction,
also with the fixed gauge derivatives.

Before substitution the three factors
in (1) at total degree $j$ have exponent
at least $j/2+3$, by (5). After substitution
the same calculation adds at least $(k-j)/2$.
At $j=0$ a constant contributes only to $k=0$.
This proves (2). In particular derivatives
at fixed $\varphi$ include the derivative
of the middle inverse with its minus sign
and both changes of the rows. No source
map was frozen in taking derivatives.

With invariant tests the first-degree
current response vanishes identically
by a rotation at the root as in
Two-current (13). It also vanishes for
the common-anchor frame, rotating at that
anchor. Such a frame uses just the
observed connector products, hence the
estimates of §2 are unchanged. Fermion
parity gives zero constant. Thus the
third derivative is precisely the
four-letter coefficient of Two-current
(14a) in that order, now bounded by (4)
at $k=3$ with the cancellation of noise.
The input on each side of Two-current
(15) has this bound. The five inverse
matrices there cost at most
$6(2b/(b+1))^5\le192$ including the
exterior permutations. Use loss
$\epsilon/2$ on each input to obtain
(3). For gauge derivatives use (5)
and (2), keeping the same invariant
test list. Neither (2) nor (3) requires
separation of the two marks because
(1) uses only two **single** insertions.

## 4. What changes if the independent noise is omitted

Take exactly the noiseless alternative
$b^{-1/2}Q_b\lambda$ with its **fine**
contact still present. Its source
polynomial is $U$ in §2. Its quadratic
matrix is $(G_b(g)-c_b1)C^{-1}$.
The Hermitian part before $C^{-1}$ is
$b^{-1}1$ by Amputation (7). Thus the
inverse exists and costs at most $b$.
With the same variables for the corresponding
source and classical field, let
$\mathcal X_{\rm mean}$ denote (1)
in just this alternative. For even $k$,
$$
             \|[\mathcal X_{\rm mean}]_k\|_\varphi
                      \le C_{\epsilon,k} a^{2-k/2-\epsilon}.        \tag{6}
$$
Indeed every degree $j$ of the Jacobian
has exponent $j/2+1$ by (4), now including
zero. The inverse has exponent $j/2-1$,
since a product with $l$ positive terms
has $l+1$ body inverses. The same count
works with gauge derivatives on the
body inverse, each extra body factor
of exponent one costing one extra
inverse. The inverse source of odd
degree $k$ has exponent $-(k+1)/2$.
For a nonlinear direct term of degree
$j$ the inductive calculation is
$$
 \frac{j+1}{2}-
       \sum_{\substack{1\le i\le j\\\mathrm{positions}}}
              \frac{k_i+1}{2}-1=-\frac{k+1}{2}.
$$
Before substitution the exchange has
exponent $j/2+2$ in degree $j$. Inserting
the inverse source subtracts $(k+j)/2$
in total. This gives (6) after the same
finite allocation of small losses as
in §3. In the original noiseless classical
units this proves decay through degree two.
For degrees four and higher (6) alone
does not prove decay, including the
first allowed invariant exchange at
degree four.

## 5. Complete response on the separated list and at zero classical field

Return to the noisy source. For the
simultaneous list of §2 the same estimates
give, coefficientwise with all its marks,
$$
 \begin{aligned}
 Z(g,\eta;\tau)/\mathcal Z
    &=e^{\eta^T C^{-1}\eta/4}
               Z(g,0;\tau)/\mathcal Z
                    +O_\epsilon(a^{1-\epsilon}),\\
 \Gamma(g,\varphi;\tau)&=\varphi^T C\varphi
                    +O_\epsilon(a^{1-\epsilon}),\\
 \mathcal K(g,\varphi;\tau)-\log\mathcal Z
    &=\varphi^T C\varphi+
           \log\!\left(Z(g,0;\tau)/\mathcal Z\right)
                    +O_\epsilon(a^{1-\epsilon}).
 \end{aligned}                                                      \tag{7}
$$
In the first line, (4) gives a power at
least one at every positive degree and
the noise change costs $1/(4b)$ in its
quadratic exponent. The reciprocal at
zero ordinary source uses (4) at $k=0$
on the marks and a bounded scalar
inverse. Hence
$W=\eta^T C^{-1}\eta/4+O_\epsilon(a^{1-\epsilon})$
in the whole mark algebra. Even in the
presence of odd shifts at $\eta=0$,
inversion in the joint ideal of odd
variables is finite. Its linear term
in $\eta$ at zero marks has the bounded
inverse of §3. In increasing total degree
in $\varphi$ and the marks, subtract
each error and apply this inverse.
All the corrections to $2C\varphi$
retain at least one error factor.
Substitution into the Legendre transform
with $C^T=-C$ gives the second and
third lines. All these estimates include
gauge derivatives. A gauge derivative
of the original scalar vacuum is zero
since it has no tilt.

For the separated normalized currents
without point insertions, Graph §4
identifies $Z(g,0;\tau)/\mathcal Z$ with
$\mathsf z_N(g;\tau)$ of Marked (8) using
the **microscopic** centered marginal
and the actual Haar image, up to every
positive power of $a$. Thus (7) gives
Marked (9)–(10) on this list at the
original birth, with error as in (7)
for comparison at the same cutoff.
For invariant tests (3) also controls
the full first possible nonlinear
exchange. For the other bare choices
in §2 no limiting assertion about
$Z(g,0;\tau)/\mathcal Z$ is needed.

For **two normalized currents of arbitrary
overlapping supports** use Marked (4)
at $\varphi=0$ and zero marks. The inverse
source here is zero, and the single
expectations vanish by parity. With
$\mathsf T_N(12)$ of Graph (4) in
the common physical scheme this gives
$$
 \left.
 \partial_{\tau_2}^L\partial_{\tau_1}^L
       \mathcal K\right|_{\varphi=0,\,\tau=0}
        =-\langle\mathsf T_N(12)\rangle_{g,0}
                           +O_\epsilon(a^{3-\epsilon}).            \tag{8}
$$
For invariant $h_i$ the error here is
zero. For general $h_i$ it is exactly
the constant term of (1). Graph §4
gives the limit of the ratio in (8)
on the selected sequence, also after
gauge differentiation. For local data
Volume applies after the cutoff limit.
The sign in (8) uses the ordered odd
derivatives, including the clover
correction in Graph (4). This conclusion
uses no limit of the separate bare
summands.

For overlapping smeared currents at
nonzero $\varphi$, the remaining
two-current numerator cannot be inferred
from two single-current bounds. The
exchange term is now controlled there.
This leaves a distinct problem about the
combined two-current numerator, in addition
to the local Ward variation and regulator
defect in Two-current (3), (6).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
