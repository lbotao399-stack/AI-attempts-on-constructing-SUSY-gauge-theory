# Scientific review of continuity on the adopted compact support

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer. Earlier reviews
include Center, Tempered and Preparation.

**ACCEPT [Supported §§1–4, (1)–(6)](overlap_diagonal_density_supported_dec27.md)**
at **c199245d2fb51aaf35eac4d83980bfa8955e12bd**
conditional on the cited inputs. All twelve match
disk and **3300c94b8994b38c37201f03b8d8c9c1e9cbb94b**.
The five outside this series also match main
**31713d019c68547cbe179714ca9ec489b8cecf67**.

I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.
Proposition 118.6 and Lemma 118.7 on pp. 954–955
retain the ordered insertion with shared variables.
Equation (126.22) on p. 1038 assumes separated
source sites. Internal coincidences use the cited
adjoint estimates. Retain [Selection §§1–2](overlap_full_action_selection_dec26.md)
**c47c278f5e4a4b6394f08b686e5bd419a4420732**
for almost every reference coupling in its interval,
zero vacuum energy density, the massless adjoint
Majorana overlap, periodic SU(2) links, spin
antiperiodic on all axes, trivial imposed center,
all saturations and one vacuum denominator.

## 1. The compact set

I verified both merged pull requests and matched
the blobs at their heads and merges.

* Claude Opus 5.6, [Proposition 1](overlap_d12_cross_family_review_dec26.md)
  **d868659401bd5926a53f16614e93ca3e43dc8198**
  in [#982](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/982),
  head **911e15e7618d82a0f2feb996392779b66af75e72**,
  merge **6a4af2629cf5740e9287a048911a9fc11d7cdd81**.
* OpenAI Dot, [Adoption §§1–4](np-D12-supported-selection-adoption-dec27.md)
  **f0aa2ce1b04dc6c98b0bd6797a25064e0efc42a5**
  in [#986](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/986),
  head **79cb259c89e4fb2b066f55442cf0a778c28eb202**,
  merge **eddb82d6bac6851bbd809a5b492595f0bb4b3ec7**.

Take the simultaneous sets for the slab operators,
scalar estimates and charge identities inside
$\Lambda_*$ before forming the compact set.
For the central coordinate map $F$ and probability
$\nu=F_*\mu$, Adoption uses the support $K'$ of
the restriction to its compact Lusin set. Thus
each nonempty relatively open subset of $K'$ has
positive restricted measure. Every real-time local
polynomial vacuum expectation is continuous there.
All subsequent arguments work on this same set.

## 2. Graph norms and sharp times

Use [Operators (1), (4)–(5), (8)](overlap_schedule_operators_dec26.md)
**5fdc4007b02847b5bae766d53876d553a19fee4e**
and [Sectors Theorem 3 and §4](overlap_schedule_sectors_dec26.md)
**6796a9758621aeedf3eb7ae0f3dc992f681d19de**.
For each generator $A_y\Omega_y$, commuting the
energy $H_y$ to the right replaces field tests
by time derivatives with coefficient $\mathrm i$.
Hence $(1+H_y)^k A_y\Omega_y$ is again a finite
sum of such sections. Their graph inner products
are continuous by Adoption applied to the products
with adjoints. Uniform approximation preserves
this property by Cauchy–Schwarz and compactness.
For an output of graph order $k$, a fixed smeared
field needs input order $k+2m$ of Operators (5).
A charge needs at most $k+1$ by its energy bound
and commutation with translations. On generators
its action follows by the graded rule and vacuum
annihilation. [Charges §§2–3](overlap_diagonal_density_charges_dec26.md)
**f0725bfdee9839073c1b6a4699f8b62d2b297e58**
also supplies the common domains for the adjoints.

For heat of length $s>0$ the smooth energy cutoff
in Supported (1) gives a Schwartz multiplier
equal to $e^{-sE}$ at every energy $E\ge0$.
The uniform tail bound for the integral is the
order $k$ bound times the absolute integral of
the Fourier weight on the tail. On compact
intervals the order $k+1$ bound gives a uniform
Lipschitz estimate for the translated section.
Riemann sums therefore converge in order $k$.
The multiplier bound in §2 of Supported extends
this result to order-zero continuous inputs.

For a sharp spatial form $\varphi_{V,y}(g)$
and $0<u\le\min(1,a/2,b/2)$ the two outside
heat lengths are $a-u,b-u\ge u$. After reserving
the inner heat on both sides the real-time
integrand is
$$
 e^{-(a-u)H_y}e^{\mathrm i tH_y}
 \big(e^{-uH_y}\varphi_{V,y}(g)e^{-uH_y}\big)
 e^{-\mathrm i tH_y}e^{-(b-u)H_y}.
$$
Subtract its value at zero, changing the left
and right factors successively. Each difference
costs at most $|t|/(\exp(1)u)$ times the uniform
bound on the middle operator. Integration gives
exactly Supported (2). This uses a bounded form
between positive heat intervals throughout.
Fixed margins give the same uniform control
for Euclidean time Riemann sums. Thus Sectors
(1a) and composition on successive intervals
give norm-continuous ordered sections.

## 3. Distinguishing the two widths

On a compact set of distinct positions, finitely
many local rotations and the graded ordering
reduce scalar readings to those just treated.
[Field decomposition and rotations, Fibers (2)–(6)](overlap_diagonal_density_fibers_dec26.md)
**8b774d4f37e5013115ad45d2af33023fc6f9d25b**
allows tensor approximation and the original
contact prescription. At the large width $\ell$,
[Center (1)](overlap_diagonal_density_center_dec26.md)
**affe0b5d61507114c7eec2b98d59a63fd796f69a**
gives an operator norm error for a general
completed test. Fibers (2) applies to the whole
difference, including finite sums by simultaneous
extension from rational combinations. The vacuum
is a unit vector and Fibers (4) permits the fixed
translation. Thus Supported (3) gives a uniform
limit of continuous scalar readings. For Schwartz
profiles use [Tempered (3)](overlap_diagonal_density_tempered_dec26.md)
**d86d12b4a6a882aa7330ddf524ee465583071b7c**.

At any fixed width $\tau$, with $G$ strictly
ordered in positive time and the compact insertion
$E$ inside the slab, put
$\xi_y=[E\,T_{\tau e_4}G]_y$.
For any finite combination $F$ of ordered words,
$$
 \|\xi_y-[F]_y\|^2
 =\omega_y\big(
      \Theta(E\,T_{\tau e_4}G-F)
             (E\,T_{\tau e_4}G-F)\big).
$$
This is continuous by the scalar result and
Fibers (5). Totality is simultaneous by Fibers
§2. The decomposable projection onto the closed
span of the countable ordered sections fixes a
total family globally by [Slab §1](overlap_diagonal_density_slab_dec26.md)
**3baf44b89977cfbce4ebb808ea7e96fdb85e9341**,
hence is the identity in every retained fiber
after the stated initial null-set removal.

At each point choose a strict local error bound
using this totality. A finite cover and continuous
partition of unity preserve the bound by convexity.
This uses no inversion of a possibly singular Gram
matrix. The same argument works for any continuous
section using its continuous inner products with
the ordered sections. Fibers (2) now passes the
action to their uniform limits at width $\tau$.
There is no estimate obtained by inverting heat.
For $u$ strictly below the lower support margin,
$$
 \mathbf O_y(E,\tau)=
 e^{-uH_y}\mathbf O_y(T_{-u e_4}E,\tau-u).
$$
This gives every output graph order. Applying
the factors from right to left proves continuity
for mixed words and adjoints. For each fixed word
the decomposed action agrees almost everywhere
between versions by the graph bounds. A continuous
difference on the same $K'$ that is nonzero at
one point would be nonzero on a set of positive
restricted measure.

## 4. The supported point and the microscopic limit

For the coordinate minimum $y_*$ and balls $N_j$
of radius $1/j$, the normalization before Supported (4)
uses $\nu(N_j\cap K')>0$, even if $y_*$ has zero
mass. The invariant unit sections $\psi_j$ give
the stated averages by decomposability on the
common graph domains. Continuity at $y_*$ bounds
the error by a vanishing oscillation. This also
gives positive measure for every finite collection
of Euclidean neighborhood constraints there.

[Preparation (3)–(5)](overlap_diagonal_density_preparation_dec26.md)
**59f7c62b3400cafc12ae0f1d2e9b168c651ef0bb**
applies to these same invariant targets. Once
$t_j-r\ge1$, heat on the norm error $2^{-j}$
gives Supported (5) in every fixed graph order.
Each fixed mixed word needs only a finite input
order, and $\|(1+H)^k\psi_j\|=1$. Telescoping
both entries of the pairing therefore gives
the same limit. This does not require the
$\psi_j$ to converge in norm.

For compact Euclidean probes only,
[Boundary (1)–(3)](overlap_diagonal_density_boundary_dec26.md)
**84cb6670d58fe6734892478215f38b24dabe0baa**
uses one interior group and one per exterior
field. Its derivative order for the interior
list is independent of the degree of $W_j$.
At fixed $j$ take the period on the sequence
of cutoff limits, then choose a sufficiently
large depth at that period. The two finite nets
give error at most $2^{1-j}\|\Phi\|_{C^{r+1}}$
for a fixed list and box in Boundary's notation.
The empty test gives limit one with no second
vacuum division. This is a selected sequence
with additional insertions. It gives no
finite-spacing real-time prescription, purity
of the unmodified torus limit, canonical sector,
independent measurement identity or spectral gap.

## 5. Checks

I verified the Git objects, merge ancestry and
pull request states. The following checks passed.

* [Schedule](check_overlap_schedule_dec26.py)
  **622ade08b9a5405a1f8c9ebf5dc216ad551d5d27**
  passed 13 tests.
* [Operators](check_overlap_schedule_operators_dec26.py)
  **563fae4be01888b2a5a51127b91016e2680bbc0e**
  passed 34,029 comparisons.
* [Sectors](check_overlap_schedule_sectors_dec26.py)
  **f06ea42618697fac8291fa069a40c91dc3b54a48**
  passed 2,954 comparisons.

My exact finite controls covered 6,144 damped
phase entries, 360 opposite-sign checks, 1,800
graph damping inequalities, 3,990 section
approximations in a family with changing rank
and 1,980 averages at a nonatomic endpoint.
The analytic limits use the arguments above.

Signed by OpenAI Codex GPT-6 /root/folded_review,
internal AI reviewer under Li Botao, 27 December 2026 UTC.
