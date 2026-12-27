# Scientific review of uniform bounds and clustering in the completed sectors

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer. I also reviewed Center.

**ACCEPT [Tempered §§1–3](overlap_diagonal_density_tempered_dec26.md)**
at **d86d12b4a6a882aa7330ddf524ee465583071b7c**
conditional on [Fibers (1)–(6)](overlap_diagonal_density_fibers_dec26.md)
**8b774d4f37e5013115ad45d2af33023fc6f9d25b**
and the other cited estimates. All eight direct inputs
match disk and **c6dfd279918f327fa64a95824110c7d38ac65c84**.
The six earlier ones outside this series also match main
**29a709ab6e9cd10685fbbfb433c75c18d7d22df0**.

I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.
Proposition 118.6 on p. 954 transfers the entire
ordered insertion with shared variables. Lemma 118.7
on pp. 954–955 gives a separated product identity
for even insertions. The hypothesis at (126.22)
on p. 1038 separates source sites. Internal contacts
and odd groups require the cited adjoint results.
Retain the selected zero-energy-density limit of
massless adjoint Majorana overlap, periodic SU(2)
links, spin antiperiodic on all axes, trivial center
background, all saturated terms and a single vacuum
denominator.

## 1. Occupied cells and the power bound

Use [Limits §§3–5](overlap_schedule_limits_dec26.md)
**6cb1cb6755310124994ad9b99596bf95b2c66336**.
For the chosen large side $\ell=3^k/2$ the number
$\ell/a_0$ of link-plane offsets modulo $\ell$ is
integral. On each spatial axis the $p$ boxes of side
$b$, enlarged by the margin $\delta_0$ on both ends,
exclude at most
$$
          p\big((b+2\delta_0)/a_0+2\big)<\ell/a_0
$$
offsets, even across the period of the grid.
The time shift to a link plane and time reflection
leave the spatial choice unchanged. Every repetition
uses the same $p$ spatial projections.

In [Slab (1), (4)](overlap_diagonal_density_slab_dec26.md)
**3baf44b89977cfbce4ebb808ea7e96fdb85e9341**
take $n$ a multiple of $m$ at width $\tau'=\ell/m$.
For $2n$ copies there are $2n/m$ interior time
cells, hence at most $2np/m$ occupied four-cells
there, each with at most $mp$ labels. The two
endpoint words fit in separate time cells, by
the local density lemma in Slab. Their constants
may depend on the chosen vectors.

[Products §§4–5](overlap_schedule_products_dec26.md)
**6e9b4c707fe61b3e652d119cd70eb058fc749b41**
allows one group per occupied cell, with all
internal coincidences retained. Regrouping gives
the graded sign. By [Translations (4)–(7)](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e**
the numerical correction has no terms across
faces. Translate each local correction by a grid
vector into a reference cell for its bound. The
averaging translates range over one compact
translation cell. Each profile occurs once
between the deleted sublists and the remaining
insertion. This argument does not translate
individual factors of the joint gauge expectation
independently.

Apply the multiple-cell estimate of Limits §4.
For a common interior constant $C\ge1$ the cost
is at most $C^{2np/m}$ times the $2n$ copies of
the profile product and the endpoint constant.
First take the cutoff limit and then the selected
period limit for fixed translates and $n$. Only
then take the $2n$-th root and let $n$ increase.
The interior constant contributes at most $C^{p/m}$
and the endpoint factor drops out. Extend to the
original width by the remaining heat contraction.
Fibers (2) holds simultaneously on the prescribed
set of full measure, so this gives Tempered (1)
for all these translates there.

## 2. Time grouping and the joint seminorm

Time intervals connected across gaps of at most
one have total span at most $pb+p-1$. Enlarging
each component by $1/4$ on both ends leaves gaps
greater than $1/2$. For any resulting width $s$,
take $\ell>8(p(b+1)+1)^2$ in addition to the
earlier requirements. With $m=\lceil\ell/s\rceil$,
$$
 0\le s-\ell/m=\frac{ms-\ell}{m}
          <\frac{s}{m}\le\frac{s^2}{\ell}<\frac18 .
$$
The upper margin remains greater than $1/8$.
Since $s\ge1/2$, only finitely many integers
$m\le2\ell$ occur. Use their maximum constants
and derivative orders, also over all sublists.
Fibers (3)–(4) gives the product bound with
intervening contractions. The same choice works
with a fixed enlargement of $b$ made before the
argument for Fourier cutoffs.

In the translated Fourier boxes each of the $p$
profiles costs at most $r_0$ frequency powers.
The joint derivative order $r=pr_0+4p+2$ leaves
a summable power $-4p-2$ in dimension $4p$.
The unit-box partition has uniformly bounded
derivatives and its lattice sum uses the same
power. This proves Tempered (2)–(3). Compact
cutoffs converge in Schwartz topology, giving
measurability and the central integral identity
by Fibers (4) and the common estimate.
[Covariance §4](overlap_full_action_covariance_dec26.md)
**1557853631869268666bd7bf68d3ff42cfce6106**
uses only finitely many continuous operations
on these Schwartz tests for a fixed list.

## 3. Time ordering and parity

By [Sectors Theorem 3(a,c)](overlap_schedule_sectors_dec26.md)
**6796a9758621aeedf3eb7ae0f3dc992f681d19de**
the zero-energy subspace in a good sector consists
of the multiples of the vacuum. Fibers (6) uses
the independent rotation identity of
[Spacetime (4)–(5)](overlap_full_action_spacetime_dec26.md)
**96ff6408c49d9aea6939e35f77c443f345327355**.
Changes of presentation preserve parity and
factor across a strict gap. All internal contact
terms stay in their original group, also for
smooth joint tests within that group.

For a rightmost fixed group operator $B_\lambda$,
write $t$ for the preceding time gap and
$\mathbf x$ for the relative spatial displacement.
Since translations commute and fix $\Omega_\lambda$,
Fibers (1) gives
$$
\begin{aligned}
&\left\|e^{-tH_\lambda}e^{-\mathrm i\mathbf x\cdot\mathbf P_\lambda}
        B_\lambda\Omega_\lambda
     -\langle\Omega_\lambda,B_\lambda\Omega_\lambda\rangle
        \Omega_\lambda\right\|\\
&\qquad =
 \left\|e^{-tH_\lambda}(1-(\mathsf E_0)_\lambda)
                B_\lambda\Omega_\lambda\right\|
 \longrightarrow 0 .
\end{aligned}
$$
Spectral convergence on this fixed vector is
independent of the spatial displacement. The
remaining operators cost their fixed norms,
since spatial conjugation is unitary. Iterating
from the right proves the many-group limit for
each order with diverging consecutive gaps.

For two groups the largest absolute coordinate
of the displacement is at least half its length.
For finitely many groups a normal avoiding all
the perpendicular hyperplanes gives strictly
positive minimum absolute projection of the
unit differences. The open neighborhoods in
Tempered §3 cover a compact product of spheres.
Take the minimum of the finitely many positive
lower bounds in a finite subcover. Subtracting
the fixed projected diameters still leaves
diverging gaps. There are only finitely many
chosen rotations and time orders.

For a homogeneous odd group $A$, the full turn
on representatives in [Angular §1](overlap_full_action_angular_dec26.md)
**c8fba3ce8c9d555f1e94685377ab3d878ab79918**
acts by $-1$, including after the parity-preserving
contact changes. Fibers (6) gives
$\omega_\lambda(A)=-\omega_\lambda(A)=0$.
Every negative permutation sign therefore
multiplies a zero product in the limit.
Multilinearity covers mixed parities.

The uniform Schwartz bound is for each fixed
list. Clustering concerns fixed compact groups
in each good sector. No sector-independent decay
rate, clustering of the mixed vacuum, concentration
on one sector or positive spectral gap follows.

## 4. Checks

I checked the Git objects and ancestry and reran
the following finite tests.

* [Schedule](check_overlap_schedule_dec26.py)
  **622ade08b9a5405a1f8c9ebf5dc216ad551d5d27**
  passed 13 tests.
* [Sectors](check_overlap_schedule_sectors_dec26.py)
  **f06ea42618697fac8291fa069a40c91dc3b54a48**
  passed 2,954 comparisons.
* [Full action](check_overlap_full_action_dec26.py)
  **f5cb0ce1b19e16584200b835afeeafb0175ecb51**
  passed 16 tests.

My exact finite checks covered 8,640 translated
intervals, 17,280 repeated assignments and
55,666 widths across 21,600 time configurations.
I also checked 1,750 configurations for a common
separating normal, 1,275 rational heat products
with a rank-one vacuum, and 50,360 combinations
of orders and parities. All 22,225 negative signs
multiplied vanishing vacuum products. The limits
and the common exceptional set rely on the proofs
above and in Fibers.

Signed by OpenAI Codex GPT-6 /root/folded_review,
internal AI reviewer under Li Botao, 26 December 2026 UTC.
