# The surviving vector fields of charge two at each large period

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E09 and E11, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **a8f4b4412fdca3f43097c42baced9ec4b06f1275**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the order of choices of §48, the
grouping of Lemma 116.4 and the ordered
coefficient and transfer rules of (116.10)–(116.11)
and Proposition 118.6. Use only the following
adjoint inputs and their hypotheses in the
estimates.

* [Local (2), (6)–(12)](overlap_physical_current_local_dec26.md)
  **1d8c0631f1ffcc0b3ae1151fd5bdd09ea1fc20d1**.
* [Line (1)–(8)](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.
* [Action Lemmas 2–3](overlap_supercharge_action_dec25.md)
  **407b0cef3ceed85256150d3a01715276e270ec4a**.
* [Stencils (1) and Lemma 1](overlap_composite_step_dec25.md)
  **00e1f47fca40616f1b903db9a731aa1e24dd7e00**.
* [Raw readings (3)–(5)](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Original distances (2), (4)–(5)](overlap_short_distance_dec25.md)
  **d15ad761d9ce7ffdf0b246d21c0c47e56441c27b**.
* [Words (1)–(5)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Deletions (1)](overlap_composite_contacts_dec25.md)
  **02e29204efe6f5ff3735143eb36d3046fb870056**.
* [Separated equations §§2–4](overlap_physical_current_deletions_dec26.md)
  **edab90a8a9682744de1942fb76ac6a3278f9a0cc**.
* [Conservation §§1–2](overlap_physical_current_breaking_dec26.md)
  **477bdb1d3696b666bd5bb1da8248c4c04b4c15c4**.
* [Matching (1)–(7)](overlap_current_comparison_matching_dec26.md)
  **9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**.
* [Columns (1)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products (3)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Limits (1), (8)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Derivatives (1), (8)](overlap_schedule_derivatives_dec26.md)
  **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**.

## 1. Which quotient is needed

Use the all-four-axis antiperiodic, massless
SU(2) adjoint Majorana measure of Line on
periodic links with trivial center background.
Keep every saturated coefficient in the
same vacuum integral. At a fixed selected
period $d$ take the kernel $\mathcal N$
of Local §5 on **all** the separated
physical and buffered auxiliary tests there.
First work on the redundant space
$$
       \mathcal V=V_3\oplus V_4\oplus
                     (V_3\otimes\mathbb R^4)
$$
of Local (2). It retains the complete
weight-four column and the separate
first profile derivatives on bilinears.
The reason for the extra coordinates is
to estimate the flux before deciding
which local representatives are needed.

**Proposition.** At all sufficiently
large selected periods, the part of
$\mathcal V/\mathcal N$ of charge two
modulo four that transforms as the
spacetime vector consists exactly of
the two vector copies
$$
                    \partial_\mu B_1,\qquad
                    \partial_\mu B_2 .                              \tag{1}
$$
Here $B_1=X_1\cdot X_2$ and $B_2=X_3\cdot X_4$
mean the two bilinear fields of Action
§5 in the given prescription, with
spin labels $1,2$ of positive and $3,4$
of negative chirality and the invariant
color pairing. One may equally use the
images of the two original fields under
Matching. The derivative is profile
differentiation with a minus sign as
in Derivatives (8). The eight coefficients
in (1) can be read from eight separated
bilinear tests with bounded inverse as
$d$ increases. No identification of
general dimension-four fits in two
prescriptions is needed.

**Count.** Under the proper signed
permutations $V_3$ in charge two consists
of the two scalars. Thus the last summand
in $\mathcal V$ contributes two vector
copies and the first none. A curvature
product has charge zero. In $V_4$ the
only candidates are
$K_{\alpha\beta\mu}$ of Stencils (1)
with equal chirality on their two slots.
At each chirality the spin factors are
the scalar alternating component and the
symmetric component, a self-dual or
anti-self-dual two-form, by the spin
representation. Each is tensored with
the spacetime vector of the derivative.

Here is the multiplicity calculation
already at the finite rotation group.
Even sign flips have four distinct
characters on the four vector axes.
Together with signed permutations
this proves irreducibility and scalar
commutant for the vector. For a pair
of distinct axes $i,j$ the sign
character on an off-diagonal tensor
also occurs on its complementary
pair $k,l$. There are three such
characters and none is the trivial
one. On the space for this character
the permutation $(ij)(kl)$ is minus
one on the two alternating planes
and plus one on the corresponding
symmetric tensors. Hence an equivariant
map from a self-dual or anti-self-dual
two-form to the tensor square of
the vector lands in its alternating
part. The two Hodge spaces there
are irreducible, since the three
characters in each are distinct
and permuted transitively. They are
inequivalent, since $(ik)(jl)$ on
the two complementary planes exchanges
them, giving opposite signs on their
self-dual and anti-self-dual lines.
By the Euclidean pairing on the
vector, the multiplicity of a vector
in its tensor product with either
Hodge space is therefore one. Thus
there are $2+2(1+1)=6$ vector copies
before division, of dimension $24$.
Taking the vector component commutes
with passage to the quotient, by
averaging a projection over this
finite group.

## 2. Four vector relations at the microscopic start

Write $N$ for the finest level in the
increasing schedule, $a_N$ for the
spacing and $h_N$ for its slot weight.
Use the centered lattice difference
$\nabla_\mu$ in Stencils (1), with
the parallel transport on each
neighbor. There is no factor $a_N^{-1}$
in this stencil. Thus
$K_{\alpha\beta\mu}=h_N^{-2}
 X_\alpha\cdot\nabla_\mu X_\beta$.
Use the same-chirality link bilinear
of Action (21),
$$
 \ell_{\alpha\beta\mu}(o)
   =h_N^{-2}\big(
        X_\alpha(o)\cdot\operatorname{Ad}U_{o,o+\mu}X_\beta(o+\mu)
       -X_\beta(o)\cdot\operatorname{Ad}U_{o,o+\mu}X_\alpha(o+\mu)
       \big).
$$
The link in this formula is the gauge
link and the spin transitions are
understood. Anticommutation and reversal
of transport give the exact equality
$$
      K_{\alpha\beta\mu}(o)-K_{\beta\alpha\mu}(o)
          =\tfrac12\big(\ell_{\alpha\beta\mu}(o)
                       -\ell_{\alpha\beta\mu}(o-\mu)\big).
$$
Consequently with a smooth profile $g$
the row
$$
      g(a_No)(K_{\alpha\beta\mu}-K_{\beta\alpha\mu})(o)
       +\tfrac12\big(g(a_N(o+\mu))-g(a_No)\big)
                                  \ell_{\alpha\beta\mu}(o)         \tag{2}
$$
sums to zero at each configuration,
also across seams. Take one alternating
pair for each chirality. Average the
map on these two vector copies under
the signed rotations fixing the root,
including their action on the axis of
the link. This keeps both the sum and
the constant weight-four reading. Its
first profile reading has the factor
$a_N/\rho_N=b_N^{-2}$, where
$\rho_N=b_N^2a_N$ as in Columns.
We will use the constant weight-four
reading for injectivity.

For the other two copies take the
two opposite choices of chirality in
Action (22). Written for the positive
slot $\alpha$ and negative output
$\dot\beta$, one row is
$$
      h_N^{-2}g(a_No)\,
             X_\alpha(o)\cdot(P_- D P_+ X)_{\dot\beta}(o).           \tag{3}
$$
Here $D$ is the original overlap
matrix and $P_\pm$ the spin projectors.
The product of the two output spin
representations is the vector. This
time the separated estimate uses
Deletions (1). In the operator convention
write $i$ for one color component of
the first slot and $l$ for the
corresponding opposite output at $o$.
First decompose $W$ by its total
charge, retaining $W^{[2]}$ for (3).
The same-chirality input to the
negative output in $X_i(DX)_l$ gives
total row charge zero and hence
has zero expectation beside $W^{[2]}$.
For the full product the deletion
formula is
$$
 \begin{split}
  \langle X_i(DX)_l W^{[2]}\rangle
       ={}&-[(1-D)C^{-1}]_{li}
                          \langle W^{[2]}\rangle\\
          &+\sum_{\substack{j\\\mathrm{fermion\ coordinates}}}
             [(1-D)C^{-1}]_{lj}
                   \langle X_i\partial_j W^{[2]}\rangle .
 \end{split}                                                       \tag{4}
$$
Here the brackets are the microscopic
matrix element between $\Omega_+$ and
$\Psi$ at fixed links, $C$ is the spin
charge matrix, and $\partial_j$ is
left exterior deletion. Indeed move the
odd $X_i$ to the right of $DX$, then
differentiate $X_i W^{[2]}$ in the
exterior variables. The first term
contains the internal contraction.
It is the matrix element of $W^{[2]}$
that vanishes by Words (5) at the
fixed links. The diagonal kernel
itself need not vanish. Every remaining
kernel reaches a distant slot.
Separated equations §§2–4 apply
verbatim to these terms with the
additional slot $X_i$. Thus, after
summing and vacuum division, the
absolute value beside any fixed
separated $W$ is at most
$C_{d,g,W}a_N^{-C'}e^{-c\delta_0/a_N}$
with positive physical margin $\delta_0$.
Both rows have zero mean by charge.
The other chirality follows by the
exchange of $P_+$ and $P_-$ in this
calculation.

## 3. The rank is preserved by the increasing schedule

**The readings.** For (2), on the
constant profile, Stencils Lemma 1
gives exactly the alternating $K$
reading and zero lower reading. For
(3), at identity the symbol from
one chirality to the other has first
term $\mathrm i\gamma_\mu p_\mu/2$
in the Euclidean momentum $p$, by
the original overlap symbol in
Action §5. The projected linear
slot test of Stencils Lemma 1 has
no constant correction in the
tested chiral component. Therefore
in the stencil coordinates the
weight-four reading of (3) is
$$
       \frac12
       \sum_{\substack{1\le\mu\le4,\ \beta=1,2\\
                   \mathrm{directions\ and\ positive\ spin}}}
            (\gamma_\mu)_{\dot\beta\beta}
                                K_{\alpha\beta\mu}                 \tag{5}
$$
up to the short-reading tail. The
formula uses the matrix entry from
positive input to negative output
of the specified Clifford matrix.
The two factors of $h_N$ in the
reading cancel the raw $h_N^{-2}$.
It is the spin-symmetric part of
(5) that gives a second independent
vector copy at this chirality. For
example its diagonal coefficient
on $K_{\alpha\alpha\mu}$ is
$(\gamma_\mu)_{\dot\beta\alpha}/2$.
Some such entry is nonzero. Since
the map out of the vector is
equivariant, its projection onto
the symmetric part is injective.
The negative input gives the same
conclusion in the other summand.
The two chiralities occupy distinct
stencil slots, including in the
symmetric parts.

The error in (5) tends to zero in
operator norm. To see this, use
the finite-block expansion of
Conservation §1, with the same short
criterion as Columns. At first degree
in the spin test the discarded terms
cost at most a sum of
$C(1+n)^C e^{-cn}$ over block lengths
$n$ outside the short range. Each
fixed chain fits the short test
eventually since its read balls
have fixed radius and $L(J_N)\to\infty$.
At flat links the moments in this
particular calculation need only
degree one, so the summable majorant
is independent of the increasing link
derivative order. Lifted chains going
around the torus satisfy the same
tail bound. The charge-two constant
$P_3$ reading vanishes by covariance
because that space consists of two
scalars. The first profile reading of
(3) is zero since $g$ is tested at
the root. Thus in the triangular
coordinates of Columns §4 the
constant $V_4$ part retains full
rank. The profile-derivative part
of (2) does not enter this constant
test.

**Transport.** Let $E$ be the direct
sum of the four vector copies just
constructed, and $Y_N$ the linear
combination of the microscopic rows
for $Y\in E$. Its one-label cost is
at most $C_{J_N}|Y|$. For (2) the
extra profile difference is bounded
in the test norm since $a_N\le\rho_N$.
For (3) use Conservation §1 on $D$,
without a link derivative and with
two slots compensated by $h_N^{-2}$.
Each chain is treated on its actual
read support with the same flag
rule. These are pre-ratio bounds
after the corresponding delays.

Take $c_N=(\mathcal P\mathcal D_N)^{-1}
\mathcal P Y_N$ in the whole space
of Local (2). For some $\kappa>0$
independent of $N$ at all large depths,
$|c_N|\ge\kappa |Y|$ by the constant
readings just proved. Here $\kappa$
is the lower bound of Action Lemma 2.
Use Local (6)–(8) starting at $N$
with zero forcing. The weight-four
complement gains $L^{-1}$ after summing
the children, by Columns (3).
For $s<N$ this gives
$$
   |Q_s|+|z_s|
       \le C_{J_N}|Y|
          \prod_{\substack{s<i\le N\\\mathrm{steps}}}
                         C_{J_i} L_i^{-1},                        \tag{6}
$$
including both projection costs.
On this space the step of the ordered
inverse $\mathcal L_{N,s}$ in Columns
(7) costs at most $C_{J_i}$ since
the maximum total weight is four.
In particular $\rho_i/\rho_{i-1}
\ge L_i^{-1}$, so the direction with a
profile derivative costs no more.
Apply the first identity of Local (8):
$$
  |\mathcal L_{N,0}c_0-c_N|
     \le |Y|\, C_{J_N}
       \sum_{\substack{0\le s<N\\\mathrm{levels}}}
            \prod_{\substack{s<i\le N\\\mathrm{steps}}}
                      C_{J_i}^2 L_i^{-1}
       \le |Y|\,2C_{J_N}^3 L_N^{-1}.                              \tag{7}
$$
In the last line increase the common
pre-ratio constants and take every
$C_j^2/L(j)\le1/2$ with
$C_j^3/L(j)\to0$ as already permitted
in Conservation §1. One must use the
one-step inverse bound here, since a
constant in a many-step estimate could
obscure the small final-step error.
It follows that
$$
       |\mathcal L_{N,0}c_0|\ge\frac{\kappa}{2}|Y|,
          \qquad |Y|\le C M_{0,N}^{1/100}|c_0|,                    \tag{8}
$$
using Columns (8) only for the second
inequality. Thus the image at zero
still has dimension $16$.

Take $|c_0|=1$. The difference between
the transported row at $s$ and
$\mathcal D_s[\mathcal L_{s,0}c_0]$
has the uniform bound
$$
                        C M_{0,N}^{1/100} M_{s,N}^{-1/2}
                          \,C_{J_N}' .                              \tag{9}
$$
Here $C'_{J_N}$ may be taken to be
a fixed power of the increasing
majorant for the pre-ratio constants
through $J_N$. More explicitly take
$C_{J_i}/L_i\le L_i^{-3/4}$ in (6).
The difference is $Q_s$ minus the
lift of $\sum_{i<s}\mathcal L_{s,i}z_i$
over earlier levels. Its sum relative
to $M_{s,N}^{-3/4}$ is bounded using
$\sum_{i<s} M_{i,s}^{-3/4+1/100}$
and Columns (8), with the local lift
cost at $s$. These constants and the
one at $N$ fit $C'_{J_N}$, including
at the starting endpoint. The delays
allow $C'_{J_N}\le C M_{0,N}^{1/100}$.
This proves (9).

**Tests of the image.** For a fixed
separated product with higher labels
the initial mixed terms vanish. The
equality of the two fields is required
only at a distance. Factor
$M_{0,N}^{-1/2+2/100}$ out of (9).
What is left grows at most as
$C M_{0,s}^{1/2}$. The mixed
forcing is bounded by a fixed power
of $M_{0,s}$ times the spare-cover
factor of Products (10). In using
that estimate for the equation row,
keep its root and all the balls in
the chains of §2, so that a remote
hit still has the required length.
The linear cost before spare cover
is at most $C_jL$. The proof of
Local (11) with one special label
therefore gives bounded rescaled
mixed arrays at the observing level
and a summable scalar tail. Restoring
the full coefficient by Limits (1)
at this fixed $d$ costs a constant.
There is no charge-two scalar on
the pure row. This argument applies
with every $W$ of Local §1, also
on any fixed configuration of
spectator collisions.

The sum of (2) is zero, and the
exponential in §2 for (3) absorbs
the growth in (8). Thus the connected
evaluation on the one-label field
with argument $a_0^{-4}c_0$ tends
to zero uniformly on the unit vectors
of this image, for each separated
$(g,W)$. Take a convergent subsequence
of the orthogonal projections onto the
images in this fixed finite-dimensional
space at $d$. The limiting projection
has rank $16$, by its trace and
idempotence. Its range lies in
$\mathcal N$, by convergence of the
basis evaluations in Local §5.
The charge-two vector subspace is
fixed and closed, so this proves
a null subspace of dimension at
least $16$ there.

## 4. Eight fixed separating tests

Use only bilinear spectators. In the
free coordinates of Original distances
(4) the equal-chirality pairs of the
two scalar bilinears vanish, and both
opposite pairings are nonzero constants
times $|x-y|^{-6}$. This follows from
the cross determinant of the two spin
slots in Action Lemma 3. Indeed each
chiral off-diagonal block of
$\slashed{x-y}\,C^{-1}$ has determinant
a nonzero constant times $|x-y|^2$,
with denominator $|x-y|^8$ from the
two spin propagators and with the
nonzero color factor three. In these
units
$$
     \partial_{x^\mu}|x-y|^{-6}
              =-6(x-y)_\mu |x-y|^{-8}.                            \tag{10}
$$
Take point separations along each
of the four coordinate axes of a
fixed common length in the unit
ball. Test against either scalar
at the second point. The resulting
matrix of the eight derivatives has
zero same-chirality blocks and two
invertible opposite blocks by (10).
For example fix the second point
at zero and take the first at half
a unit along the chosen axis.
Each nonzero direction entry is
then $-6\cdot 2^7$ times the
corresponding kernel constant.
Replace each evaluation by smooth
integral-one bumps of sufficiently
small support on the fixed disjoint
balls. The entries converge to the
point values by continuity there.
Use the derivative on the first
profile with a minus sign. The
smoothed matrix is still invertible.

Scale those profiles to the level
$q$ of the **original** integration.
The derivative on the first profile
costs $1/a_q^1$, a common nonzero
factor on all columns. Original
distances (2), (4)–(5) on the
normalized fields at that level
with the scalar multipliers of
Action Lemma 3 give the above free
matrix in the small-scale limit.
In particular after the two physical
limits choose **one fixed** sufficiently
large original $q$ for which that
matrix is invertible. Undo the
fixed changes on the bilinear
coordinates and all common nonzero
factors. Matching (7) carries the
result to scheme 2. Its matrix $U$
preserves this two-dimensional
charge space and commutes with
differentiation of the profile. The
test vectors and the eight argument
vectors can now be held fixed in
the second reference coordinates.

The resulting matrix of separated
tests of $\omega_d$ converges entrywise
to this invertible matrix as $d$
increases along the selected periods,
by Limits (8) and Matching. Its
inverse is bounded uniformly for
all sufficiently large such $d$ by
continuity of finite matrix inversion.
The same conclusion holds if the
field arguments converge to those
fixed vectors and the corresponding
basis change stays invertible.
All these tests have zero disconnected
part by charge. Thus the surviving
dimension is at least eight. By
§§1–3 it is at most $24-16=8$.
This proves the proposition for
each sufficiently large selected
period, including the bounded test
inverse. In particular the sixteen
null directions have exhausted the
null part in this channel.

The result uses the raw link and
equation rows to bound the dimension
of the image, without replacing any
of their individual transported
coefficients by a classical value.
The representatives (1) are already
present on the external list under
Derivatives (8). There is no new
physical choice of the redundant
weight-four columns and no assertion
that all their classes are known in
other charge or tensor components.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
