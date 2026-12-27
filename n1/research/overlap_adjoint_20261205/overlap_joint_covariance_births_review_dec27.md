# Scientific review of shared ordinary noise at displaced cells

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08 and D11.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer. I also reviewed Graph.

**ACCEPT [Births (1)–(4)](overlap_joint_covariance_births_dec27.md)**
at **0b341b33655da0de457fce1398ceb32b869fe49e**
conditional on the [Cells realization](overlap_joint_covariance_cells_dec27.md)
**c97997802f0e42f8f3f861d6c1ad1acb042ef834**.
I checked all eleven input hashes. Apart from Cells the
ten inputs match **85782daefec3be7f312df94dc11452544651ad43**,
including [Graph](overlap_joint_covariance_graph_dec27.md)
**94b7a370eb5b569bb98d6f5b590e25df6b9037e5**.
The nine older inputs also match main
**b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

I used the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955.
Transfer preserves one ordered insertion with all
shared draws. The specific birth covariance needs
the adjoint calculation. Keep the massless adjoint
Majorana overlap, periodic SU(2) links, four antiperiodic
spin axes, zero angle, trivial imposed center,
all saturated terms and the original vacuum denominator.

## 1. Available coordinates and signs

[Tree coordinates (1)](overlap_mixed_family_dec25.md)
**5f0685ba0bccbb970885783c60819db6a08d3579**
and [Fixed limit §§1,4](overlap_joint_schedule_limits_dec26.md)
**61cffc261002b5877ff8a6035100c614e8fbff8b**
supply both ordinary coordinates on the same cell.
For microscopic spacing $a$ and cell width $w=ah$,
$h=3^k$, the signed coisometry $Q_h$ obeys
$Q_hQ_h^T=1$ and commutes with the spin charge.
The identity $w^{5/2}h^{-1/2}=a^{1/2}w^2$ matches
the mean row exactly. Subtracting it makes the fine
column of Births (1) vanish. The noisy part alone
retains the birth columns.

In [Mixed entries (2)](overlap_division_joint_dec24.md)
**a6eabf5dfdace4684494449f516d7c7c81bdc2af**
and [Contacts (1)](overlap_joint_schedule_contacts_dec26.md)
**24bc7c181e95df09246f538a18e4f703027665f6**
this removes the mixed term, the fine ordinary contact,
the fine ket argument and the incident terms involving
this difference. It does not remove the compulsory
saturation terms on other rows. In left source order
the scalar multiplying $C^{-1}\otimes 1_3$ for the
same cell, with $C$ the spin charge, is
$$
 w^4\sum_{\substack{1\le j\le k\\\mathrm{common\ births}}}
          a3^{j-1}
 =\frac{w^4a(h-1)}{2}
 =\frac{w^4(w-a)}2 .
$$
Disjoint cells at this width have disjoint columns.
The scalar is zero at $h=1$. The extra half in the
quadratic exponent counts the two orders of each
skew entry. The sign of a physical pair is the
opposite, from the single conversion on the full list.
These are polynomial identities before division.

## 2. A common supply of cells and endpoint frames

For example, with $v_l=3^{-l}/32$ the displaced small
side, the choice $m_l=2l+4$ in Births §2 gives
$v_l/w_l=3^{l+4}$. In the four-dimensional inscribed
cube of side $v_l/5$ the half diagonal is $v_l/5$.
It fits strictly in the ball of radius $v_l/4$.
Even allowing one cell per axis for alignment and
four layers for the margins, the number per axis is
at least
$$
 \left\lfloor 3^{l+4}/5\right\rfloor-5\ge2l+1 .
$$
Use distinct cells within each small cell $A$ in
a fixed order. Distinct $A$ have disjoint interiors.
These choices can precede the input list and the
period. Use only the finite restriction of this
assignment at each fixed refinement. The original
links and plaquettes fit with a margin.

For the [frame construction](overlap_slice_target_dec23.md)
**ac920b7f11814c6c1ee7133805c94b1ae757c1d0**
only the real columns and the ordered orthonormalization
are used. Positive common scaling cancels. Condition on
the common plaquette edge in the grid marginal. Each
loop retains a private Haar factor. In the triangular
pair the same argument uses private intervals. This
proves independence within each pair in its marginal.
No independence conditional on the other graph
observations is needed. Haar on the unit quaternions
gives a nonzero imaginary part with uniform direction
almost surely. The parallel and zero cases have measure
zero and the assigned frame there remains zero.

In the notation of Births, under adjoint rotations at
the displaced vertex and original corner the matrix
$S_{A,k}$ transforms by the first rotation on the left
and the transpose of the second on the right. Thus
$S_{A,k}^T L_{i,A}^T f_i$ is a column at the original
corner, with $L_{i,A}$ starting at the displaced vertex,
after cancellation of the initial ray segment in Cells.
Even when the rounding conventions differ there is no
assumed equality of site rotations. At fixed $l$ these
are bounded Borel multipliers of finitely many admitted
source coordinates. The joint graph marginal preserves
the null sets just found, also after multiplication by
bounded tests of those very loops. Orthogonality can
therefore be used before projecting out any argument.

## 3. The ordered pair and the successive limits

For two noisy labels of widths $u_i,u_j$ only common
$(A,k)$ survive. On such a pair the two factors of
(3) multiply the same-cell skew block by
$v_l^4\delta_k/w_l^5$, where $\delta_k$ is the width
increment of Births §2. Including the microscopic
factor gives exactly
$$
 \frac{v_l^4\delta_k}{w_l^5}\frac{w_l^4(w_l-a)}2
        =\frac{v_l^4\delta_k}{2}(1-a/w_l).
$$
This checks the weight. Orthogonality in the proof is
used in the limiting graph law. In particular remove
the cutoff at fixed $w_l$, then take the selected period
limit, before the refinement limit. The second budget
of one noisy label gives $u_i^5|f_i|^2$. The first
budgets of the two terms separately give
$u_i^5|f_i|^2/w_l$ each on the full-rank set.
Only their finiteness at fixed $l$ is required.

The color matrix in source order reduces pointwise to
$L_{i,A}L_{j,A}^T$. If $i$ is the larger cell its
transport factors through the corner of $j$. This
gives exactly $Q_{ij}$ of Cells (1), from $j$ to $i$.
Reversing the pair transposes that connector.
The common increments sum to $\min(u_i,u_j)$,
including the first increment $v_l$. The number of
common cells times $v_l^4$ is the intersection volume.
This proves Births (4), including equal cells and
disjoint cells. Reusing the same differences on every
occurrence gives all higher coefficients by the
ordered exterior exponential and commutes with
restriction. Averaging each connector separately
would not justify that step.

The limiting pair is exact at each sufficiently fine
fixed refinement. It is bounded on the original list,
so the $C v_l$ error for mean entries in Cells §4
survives telescoping with these additional entries.
A shrinking physical width has vanishing birth by
Fixed limit §3 in the stated order. For the two
halves use the images of the actual sites and loops.
The real weights introduce no new phase. The sign
per reflected odd pair is the one in Grid halves (2)
and cancels the word reversal on the nonzero measured
blocks. This result concerns one common transported
system of fixed lists. It gives neither a uniform
joint cutoff and refinement estimate nor an identity
of different microscopic blocking maps. No grade.

## 4. Checks performed

I used **git rev-parse**, **git hash-object**, **git merge-base**,
**sed**, **rg** and Python. These passed in this directory.

    python3 -I -B -W error check_overlap_division_joint_dec24.py
    python3 -I -B -W error check_overlap_joint_dec24.py
    python3.13 -I -B -W error check_overlap_joint_schedule_dec26.py
    python3 -I -B -W error check_overlap_slice_dec23.py

The counts were 195,843, 37,207, 13 and 63,963
respectively. My independent rational controls
checked 180 same-cell weights, 72 packing counts,
324 pairs of budgets, 7,770 ordered width pairs and
38,850 finite-spacing factors. I used 128 rational
rotation examples from integer quaternions, including
nearly parallel columns, checking endpoint covariance,
the transformed profiles and shared gauge multipliers.
I checked 384 rank-loss cases and 256 ordered
connectors. Reversing the connector changed 118 of
the 128 scalar tests. These finite tests do not
establish the analytic estimates or limits.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 27 December 2026 UTC.
