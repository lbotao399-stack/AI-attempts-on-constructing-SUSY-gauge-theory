# Scientific review of vacuum preparation by reflected low-field words

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer. I also reviewed
Local, Center and Tempered.

**ACCEPT [Preparation (1)–(5)](overlap_diagonal_density_preparation_dec26.md)**
at **59f7c62b3400cafc12ae0f1d2e9b168c651ef0bb**
under the stated assumptions. All nine direct inputs
match disk and **65e3f50dbf830e71ad10ff11815cc45283431f46**.
The five older ones outside this series also match main
**29a709ab6e9cd10685fbbfb433c75c18d7d22df0**.

I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.
Proposition 118.6 and Lemma 118.7 on pp. 954–955
retain the ordered insertion and shared variables.
The donor's (126.22) on p. 1038 separates source
sites. The middle insertion uses the cited adjoint
extension at coincidences. Use [Selection §§1–2](overlap_full_action_selection_dec26.md)
**c47c278f5e4a4b6394f08b686e5bd419a4420732**
at zero vacuum energy density for the massless
adjoint Majorana overlap with periodic SU(2) links,
spin antiperiodic on all axes, trivial center
background, all saturated terms and one vacuum
denominator. Take the cutoff limit at fixed period,
then the selected period limit, before the boundary
limit of Preparation.

## 1. One simultaneous selection

By [Fibers (2)–(6)](overlap_diagonal_density_fibers_dec26.md)
**8b774d4f37e5013115ad45d2af33023fc6f9d25b**
and [Tempered (3)](overlap_diagonal_density_tempered_dec26.md)
**d86d12b4a6a882aa7330ddf524ee465583071b7c**
the countable Euclidean readings $z_i$ have bounded
measurable representatives on one set of full
measure. Assign arbitrary values in their disks
on the discarded null set. The countable product
has a countable base. The union of its null open
basis sets is null for the image probability.
Remove its preimage before the compact choice in
[Boundary selection §1](np-D12-central-sector-selection-boundary-dec27.md)
**b9eca4d02f930e260e222476bee81e28c995c7cc**.

The real-time coordinates used there are a
different list. The compressed operators of
[Sectors Theorems 1–3](overlap_schedule_sectors_dec26.md)
**6796a9758621aeedf3eb7ae0f3dc992f681d19de**
can be chosen countably with total vacuum images
on the invariant space. Their abelian von Neumann
algebra has a cyclic vector and hence is maximal
abelian there. Its coordinates generate the central
measure algebra. Removing the null discrepancies
for a countable separating family gives a Borel
injection on the remaining good set. Its image is
Borel with Borel inverse by Lusin–Souslin. Inner
regularity gives the compact subset inside this
image. Minimizing the real coordinates successively
leaves one point there. This puts the selected
$\lambda_*$ in the required Euclidean support
preimage, independently of the later probe.

Every neighborhood in (1) is the inverse image
of an open cylinder containing the selected
readings, so $\mu(B_j)>0$. The normalization of
$f_j$ gives $\|f_j\Omega\|=1$. For a fixed test
$E$ choose an approximant $E_i$ on the same list.
When $j\ge i$,
$$
\begin{aligned}
 &\left|\int_\Lambda |f_j|^2\omega_\lambda(E)\,d\mu
                        -\omega_{\lambda_*}(E)\right|\\
 &\quad\le 2^{-j}
        +2\sup_{\lambda\ \mathrm{good}}
                  |\omega_\lambda(E-E_i)| .
\end{aligned}
$$
The second term can be made arbitrarily small
by Tempered (3), using a rational box containing
the supports. Finite component sums follow by
linearity. No atom or Hilbert norm limit of the
vectors $f_j\Omega$ is required.

## 2. Density in the prescribed box

[Generation Theorem 2(b) and Corollary 2](overlap_schedule_generation_dec26.md)
**702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**
and [Local, corollary](overlap_diagonal_density_local_dec26.md)
**35515869cc1bde938293cc00fcd9a11ad9090df2**
give totality of the identity and separated
words in the 30 fields of dimensions $3$ and
$7/2$ in the completed Hilbert space.

For each length and field order the fixed open
box contains a nonempty open set of strictly
increasing positive times. Orthogonality to the
box smearings gives zero pairing with the point
vectors there. [Slab §1](overlap_diagonal_density_slab_dec26.md)
**3baf44b89977cfbce4ebb808ea7e96fdb85e9341**
uses [Operators (24), (26) and Lemma 2(c)](overlap_schedule_operators_dec26.md)
**5fdc4007b02847b5bae766d53876d553a19fee4e**
to give analyticity on that connected ordered
domain using the spectral cone. The argument
keeps the field list fixed. Continue the zero
pairing, permute the ordered fields with the
graded signs, then use norm continuity at equal
times with distinct points. Integration now
gives orthogonality to every separated smearing
of the low fields. Centering merely adds terms on
sublists and the identity.

The vector $f_j\Omega$ is invariant under all
translations. Sectors Theorem 1 annihilates
the invariant projection of every odd word.
Odd and even parts are orthogonal by parity,
so dropping the odd part cannot increase the
distance. Countable profile choices on strictly
separated boxes and rational complex coefficients
still give (3) by continuity. The same box works
for every $j$.

## 3. Reflected translations and the unit probe

For a fixed probe $E$ supported in $-r<x_4<r$
let $A=\mathbf O(T_{r e_4}E,2r)$ and
$\psi_j=e^{-(t_j-r)H}[W_j]$ once $t_j>r$.
Slab §1 and Fibers (3)–(5) give
$$
\begin{aligned}
 \langle\psi_j,A\psi_j\rangle
 &=\omega\big((T_{(r-t_j)e_4}\Theta W_j)
       (T_{r e_4}E)(T_{(t_j+r)e_4}W_j)\big)\\
 &=\omega\big((\Theta T_{t_j e_4}W_j)
                    E(T_{t_j e_4}W_j)\big).
\end{aligned}
$$
Reflection reverses the first word. The second
line translates everything by $-r e_4$ without
permuting a factor. The gaps are strict. All
internal contacts of $E$ remain in $A$.

Heat fixes the invariant vector and contracts
the error in (3), uniformly in $t_j>r$. Thus
$$
\begin{aligned}
 \|\psi_j-f_j\Omega\|&\le 2^{-j},\\
 \big|\langle\psi_j,A\psi_j\rangle
      -\langle f_j\Omega,A f_j\Omega\rangle\big|
 &\le\|A\|\,2^{-j}(\|\psi_j\|+1)\\
 &\le\|A\|\,2^{-j}(2+2^{-j}) .
\end{aligned}
$$
Slab (2) bounds $A$ for this fixed probe. Its
diagonal pairing is the integral in §1 by
Fibers (4). Every $t_j\to\infty$ eventually
exceeds $r$. There is no comparison of a rate
of heat decay with the size or degree of $W_j$.
For $E=1$, $A=e^{-2rH}$ and the invariant
pairing is exactly one. This proves the limit
without a second vacuum division.

The preparation is an existence statement with
chosen, possibly growing polynomial insertions.
It gives no purity of the empty torus limit,
positive weight on individual configurations,
fixed degree sufficing for all accuracies,
canonical sector, or spectral gap.

## 4. Checks

I verified the Git objects and ancestry and
reran the finite checks.

* [Generation](check_overlap_schedule_generation_dec26.py)
  **474d50924866cfcbecd01d72961a24d4e23261e9**
  passed 146,760 comparisons.
* [Operators](check_overlap_schedule_operators_dec26.py)
  **563fae4be01888b2a5a51127b91016e2680bbc0e**
  passed 34,029 comparisons.
* [Sectors](check_overlap_schedule_sectors_dec26.py)
  **f06ea42618697fac8291fa069a40c91dc3b54a48**
  passed 2,954 comparisons.

I checked 1,830 exact moments of normalized
shrinking intervals at a nonatomic endpoint,
2,240 rational shifts with reversal and 3,600
finite heat pairings with norm-one matrices.
The bound in (5) was attained in 40 scalar
controls. The good set, box density and limits
rely on the analytic arguments.

Signed by OpenAI Codex GPT-6 /root/folded_review,
internal AI reviewer under Li Botao, 26 December 2026 UTC.
