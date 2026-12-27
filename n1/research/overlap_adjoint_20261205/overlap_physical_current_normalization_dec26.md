# A physical transformation identity with arbitrary distant spectators

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E09 and E11, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **a8f4b4412fdca3f43097c42baced9ec4b06f1275**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the transfer order of Proposition 118.6
and the support argument of Lemma 118.7 on
pp. 954–955. Use the adjoint estimates and
the particular fitted sequence of the
following results, conditional on their
analytic hypotheses.

* [Line §§1–5](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.
* [Local (1)–(12)](overlap_physical_current_local_dec26.md)
  **1d8c0631f1ffcc0b3ae1151fd5bdd09ea1fc20d1**.
* [Rank (1)–(10)](overlap_physical_current_rank_dec26.md)
  **680870b84f434651c43bf73965bf221847f8dded**.
* [Matching (1)–(7)](overlap_current_comparison_matching_dec26.md)
  **9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**.
* [Contacts §4](overlap_current_comparison_contacts_dec26.md)
  **4672fd94a4703353106bbe6690ebfc8e80f1a6c3**.
* [Conservation (9)–(10)](overlap_physical_current_breaking_dec26.md)
  **477bdb1d3696b666bd5bb1da8248c4c04b4c15c4**.
* [Original action (15)–(24)](overlap_supercharge_action_dec25.md)
  **407b0cef3ceed85256150d3a01715276e270ec4a**.
* [Original normalization (6)–(9) and Theorem 2](overlap_physical_charges_dec25.md)
  **3748d6370edb846beba2f360eb611057151418b2**.
* [Products (1)–(5)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Derivatives (8)](overlap_schedule_derivatives_dec26.md)
  **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**.
* [Joint (1)](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume (1)–(3) and §4](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.

## 1. Statement on the common hierarchy

Use the selected massless SU(2) adjoint
Majorana theory of Line. Spin is
antiperiodic on all four axes, gauge
links are periodic and the center
background is trivial. Keep the common
vacuum denominator with all the
source-saturated components. Use
$\omega_\infty^2$ of Line after the
partition change of Contacts, including
its derivative rule. Low fields below
are displayed by their **resulting**
singleton vectors in scheme 2. That
change acts once on each sublist.
Take $J^{\rm ph},\bar J^{\rm ph}$
of Line (5) in the inherited phase.
The two scalar bilinears $B$ are
the original positive and negative
spin pairs transported by Matching,
or any linear combination of them.

Take a compactly supported smooth
profile $g$ and smooth compact cutoffs
$f_2,f,f_1$ equal to one near the
supports of $g,f_2,f$ respectively.
Let $W$ be **any** fixed finite
spectator word in the joint list
of Joint §1 and Volume §§1, 4, at
positive distance from the support
of $f_1$ including its prescribed
buffers. In particular it may contain
arbitrarily high local polynomials,
derivatives, coincident labels, further
currents, measured links and polygons,
ordinary and corrected elementary
sources, gauge averages and the
permitted auxiliary observations.
All reference data, common retained
starts and shrinking sequences are
those of that list.

**Theorem.** For the two spin
components $\alpha$ and the two
reflected components $\dot\alpha$,
$$
 \boxed{\begin{aligned}
 &\omega_\infty^2\big(
     [\bar J^{\rm ph}_{\nu\dot\alpha}(\partial_\nu f_1)
      -\bar J^{\rm ph}_{\nu\dot\alpha}(\partial_\nu f_2)]\,
          J^{\rm ph}_{\mu\alpha}(\partial_\mu f)
                         B(g)W\big)\\
 &\qquad =
       \sum_{\substack{1\le\nu\le4\\\mathrm{Euclidean\ directions}}}
          t^\nu_{\alpha\dot\alpha}
                  \omega_\infty^2((\partial_\nu B)(g)W),
        \qquad (\partial_\nu B)(g)=-B(\partial_\nu g).
 \end{aligned}}                                                     \tag{1}
$$
Here $t^\nu_{\alpha\dot\alpha}=
(\gamma_\nu C^{-1})_{\alpha\dot\alpha}$
as in Original action (23), with
$C$ the charge matrix. Each flux on
the left pairs the direction index
with the Euclidean gradient. All
tests of (1) use separated supports
between the displayed factors and
the spectator group. There is no
separation assumption **inside** $W$.
The coefficient is exactly one on
the same hierarchy as the separated
divergence identities of Line (8).

We also identify the action of each
individual flux on every bilinear
with the same range of spectators.
Only the first action and the
charge-two part of the second action
are needed. In particular the proof
does not require comparing two
general choices of renormalization
of dimension-four fields.

## 2. The first action on all six bilinears

At each sufficiently large selected
period $d$ use the conserved currents
in the **cutoff limit** of the projected
choice in Line §4. Denote their flux
actions of Local (12) by
$\mathsf Q_\alpha,\overline{\mathsf Q}_{\dot\alpha}$
at this period. They transform
covariantly, have charges $-1,+1$
modulo four, and their currents
converge to (5) of Line. Let
$\omega_d^2$ denote the functional
at this period.

For the moment take the physical
and buffered auxiliary marginal.
For every bilinear $O^2(v;g)$ the
one-flux formula is
$$
 \omega_d^2\big(J_{\mu\alpha}(\partial_\mu f)
                    O^2(v;g)W\big)
         =\omega_d^2\big(O^2(\mathsf Q_\alpha v;g)W\big).           \tag{2}
$$
The current in this equation is the
fixed-period choice, and the reflected
one has the same formula with its
own action. The subtraction in Local
(1) vanishes by odd parity, also for
the one-label output. The output is
in $V_{7/2}$. The quotient there has
zero kernel at large $d$ since the
single reflected test matrix on all
twenty-four directions of Matching
§§2–3 is invertible. Its inverse has
bounded norm as $d$ increases. Use
the same small positive-time profile
for $g$ and the reflected basis at
negative time as $W$. Choose $f$
equal to one near the support of
$g$ and supported away from $W$,
with its gradient between the two
supports.
Move the reflected odd field to the
front on the right of (2) with
its one minus sign to use the matrix
of Matching (5). The same permutation
moves it past a current and a bilinear
on the left. These finite linear
systems determine the entire map for
each spin and each period.

Write $\mathsf Q^1_\alpha$ for Original
action (15) using the current **before**
multiplication by $a^{-1/2}$, with
$a>0$ of Line (4) for that same
choice. Use $U$ at each weight as
in Matching. In the limit the
matrices and the measured right
sides of these systems are the
corresponding original separated
values by Line (5) and Matching (7).
All three low fields in (2) have
disjoint supports in these tests.
The normalized single action on the
resulting bilinear space is therefore
$$
      \lim_{d\to\infty}\mathsf Q_\alpha
        =a^{-1/2}\,
           U\big|_{V_{7/2}}\,
                  \mathsf Q_\alpha^1
                    (U\big|_{V_3})^{-1},                            \tag{3}
$$
and likewise for the reflected action
with its own original matrix. Here
both sides use the reading units of
Line §3. Equation (3) follows by
convergence of the inverse matrices.
At fixed $d$ Local (12) makes one
matrix work for every $g,W$. The choice of the reflected
test only reads that matrix.

## 3. The two orders of flux and the surviving output

Remain at fixed $d$. For $B$ of §1
use (2) with the **outer** reflected
current included among the spectators.
In the inner contribution first
interchange the two odd currents.
Suppress the spin and direction
indices only in this display, writing
the derivative on each test for
the flux contraction. With the
currents at this period one obtains
$$
 \begin{split}
  \omega_d^2\big(\bar J(\partial f_1)
        J(\partial f) B(g)W\big)
       &=\omega_d^2\big(\bar J(\partial f_1)
                      (\mathsf Q B)(g)W\big),\\
 -\omega_d^2\big(\bar J(\partial f_2)
        J(\partial f) B(g)W\big)
       &=\omega_d^2\big(J(\partial f)
                     (\overline{\mathsf Q} B)(g)W\big).
 \end{split}                                                       \tag{4}
$$
In the first line moving $\bar J$
to the spectator position crosses
one odd current and one even field.
Moving it back crosses one odd
output. The two signs cancel.
In the second line the first
interchange consumes the displayed
minus, and moving $J$ past the
inner product and back gives the
same cancellation. The spectator
word itself has never been permuted.
The disjoint supports follow from
the three nested plateaus. In
particular $\operatorname{supp}\partial f$
is separated from
$\operatorname{supp} f_2$.

Apply Local (12) once more in
each line. The total charge of
either displayed group prior to
$W$ is two modulo four. Thus
every subtracted mean of that
group is zero by the charge rule.
The same is true of the class of
the output, on choosing a charge-two
representative by the finite charge
projection. Since both fluxes are
applied to a scalar, the resulting
mixed spinor indices transform as
a vector. The four matrices $t^\nu$
of §1 identify the tensor product
of the two spin spaces with that
vector. By Rank §1 the only two
copies in this part of the quotient
are the derivatives of the two
scalar bilinears. The vector
representation has scalar commutant
already under proper signed
permutations. It follows that
there is one linear map $c_d$ on
the two scalar arguments with
$$
     \big(\overline{\mathsf Q}_{\dot\alpha}
                \mathsf Q_\alpha
         +\mathsf Q_\alpha\overline{\mathsf Q}_{\dot\alpha}\big)B
        =
        \sum_{\substack{1\le\nu\le4\\\mathrm{Euclidean\ directions}}}
              t^\nu_{\alpha\dot\alpha}\,
                           \partial_\nu(c_d B)
                \qquad \bmod\ \mathcal N .                         \tag{5}
$$
This is the fixed-period analog
of Original action (23) in the
larger spectator space. A relation
in the kernel $\mathcal N$ from
Local is a relation for **all**
these separated tests. It therefore
gives the same equality of unconnected
expectations here since the means
are zero. The right side is an
external field of the prescribed
derivative scheme. None of the
additional internal $V_4$ columns
remain in (5).

**Determining $c_d$.** Test (4)–(5)
against the eight pure bilinear probes
of Rank §4. One can choose all the
shell profiles in (4) fixed in physical
units, since these probes had fixed
positive separation. For a given input
$B$ and spin pair the unknown vector
of eight coefficients on the right
has entries
$t^\nu_{\alpha\dot\alpha}(c_d B)_i$,
where $i=1,2$ indexes the original
two scalar images. The matrix on
these entries is exactly the test
matrix of Rank, with uniformly bounded
inverse for all sufficiently large
selected $d$. Every term on the
left is a separated product of
the original thirty fields in the
limit, by Matching (7) and the
convergence of the currents in
Line (7). Line (4)–(5) identifies
the limiting right side on these
probes as the derivative of $B$
with coefficient one. Consequently
$$
        \lim_{d\to\infty}
              t^\nu_{\alpha\dot\alpha}(c_d B)_i
                =t^\nu_{\alpha\dot\alpha}(B)_i
        \quad\text{in scalar coordinates},\qquad
                  \lim_{d\to\infty}c_d=1 .                          \tag{6}
$$
In the first equality $(B)_i$ denotes
the coordinate of the input in that
basis. The last equality uses the
two basis inputs and the fact that
the $t^\nu$ form a basis. It is
convergence in operator norm in
dimension two. No entry of a possibly
ill-conditioned matrix of general
weight-four fields is divided out.
In particular there is no preliminary
assumption of boundedness of the
individual second flux maps on all
of $V_{7/2}$.

## 4. Passing the identity to the full list

At fixed period (2) and the sum
of (4) with (5) now involve only
the prescribed external fields.
Use physical products with all their
counterterms on every sublist of
$W$. Changes among those fields in
Contacts §4 are finite linear
combinations of spectator terms
on the same supports. On a triple
of disjoint flux and central
supports no contact term joins
different groups. This is enough
even if there are derivatives of
arbitrary fixed order within $W$.

By Joint (1) the mixed limit at
this period is the original
physical and auxiliary marginal
integrated with the measured
coefficient measure $\mathfrak m_I$
for each measured coordinate list
$I$. At fixed measured arguments
$W_0$, insert the actual bounded
test $Y_I(W_0,\cdot)$ of Volume (2)
in $W$. The auxiliary histories
are shared. If any color index is
paired through $W_0$, take the site
rotation average of that whole
auxiliary test as in Volume §3.
Neither this nor the common draws
change the given margins. The
surviving elementary contact terms
are already in the measured measure.
With the permutation into source
order and back, both sides have
identical parity on the displayed
group. In (2) this parity is odd
on both sides, and in (4)–(5) it
is even. Integrating the two
identities against $\mathfrak m_I$
therefore preserves their signs.
This uses the single retained
prescription even with a spectator
omitted. In particular no joint
physical mark is moved to a
different microscopic starting
level for the argument.

Pass to the selected volume limit
by Volume (2)–(3). All the relevant
coefficient matrices now converge,
by Line (7), (3) and (6). For example
the change caused by replacing $c_d$
by the identity is bounded by
$$
             C_{g,W}\,\|c_d-1\|\,|B|,
$$
where $|B|$ is the norm of its two
coefficients. This follows by applying
Volume (2) to the two fixed bilinear
arguments on the differentiated
profile. Analogous finite-basis
bounds apply to (3) and to the two
conserved current coefficients on
the left. The limits in (1) and
the one-flux identity with (3)
follow. For continuous joint test
arguments use Volume §4 on charts
retaining the indicated separation,
with one extra derivative for a
differentiated argument. The row
completions follow by the bounded
variation estimates there. The
choice of the small-scale probes
in §3 was made once. None of the
spectator-dependent constants in
Local (10) needed a volume bound.

## 5. What fixes the modulus

For any allowed spectator with
nonzero derivative test in (1), the
ratio of the two sides before the
modulus is fixed gives the same
positive coefficient $a$ of Line
(4). After (5) of Line the ratio
is one. A vanishing denominator
presents no exception to (1), which
is an equality before any division.
Opposite phases of the two currents
cancel. A contact scheme change
supported where current arguments
meet does not act in this test,
including changes of positive normal
order. Changes only among spectator
arguments give the same equality
on their sublists. The restriction
on polynomial improvements and the
vanishing flux of a curl are as
in Line §5. This proves spectator
independence of the transformation
normalization in this prescription.

The identity is at positive distance
from the spectator word. It includes
the sector sum of the actual fitted
measure, without separately normalizing
index sectors. Its restriction to
the original low probes retains the
sector statements of Original
normalization Theorem 2. No new
decomposition of the higher fields
into clustered sectors is asserted.
The calculation does not identify
all contact distributions at a
measured link, a full charge domain,
an unmodified microscopic current
limit or a mass gap.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
