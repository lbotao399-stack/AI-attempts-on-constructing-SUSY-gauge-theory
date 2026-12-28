# Two separated action events in the original massless source

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root. Adjoint overlap,
D01.2 for Xu U1. Input 122d9719091d03af62ff0c74b2427ef60b07a607.
Research in this directory. No grade change.

We use the actual microscopic marked expansion to treat both
ends of a positive inverse contribution. Distant action events can
be required together inside the same positive two-label estimate.
This avoids a singular-value sublevel assumption for sources
restricted to the high-action boxes below.

## 1. Normalization and inputs

Fix the selected physical period and take the corresponding
subsequence of the unmarked massless trajectory, with all four spin
directions antiperiodic. Set $a=a_N$, $x=\log(1/a)$,
$y=x_N\asymp x$, $S_y=\exp((\log\log y)^2)$,
$t=y^{-1/2}S_y$ and $b_N=\lceil(\log y)^2\rceil$.
Write $r_p=\|I-U_p\|$ in the fundamental representation,
$S_p=r_p^2/2$. Thus $S_p=1-\frac12\operatorname{Tr}U_p$.
The real coefficient at the first integration is
$z=\beta_{\rm bare}+2\kappa=\beta_N$ and
$z/x\to3/\pi^2$. This follows from Trajectory (3) and Running (3)
with $s=0,m=N$, since the mean of $S_{x_j}^{-1}$ tends to zero
and $x=N\log L+O(1)$. Use the same increments as justified in
Hierarchy §2. Keep $z$ in the exponential rate.

We use the following estimates at their stated parameters, including
the common target deficit bound. The table gives Git blobs at the
input commit.

| Input | Blob |
|---|---|
| [Common §1](../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md) | 7b906167516995dad0b39bbe0d74309ae5ea4eb4 |
| [Hierarchy §2](../overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md) | d952bce1348f10fc89a440d6ccea41c82a26e0b8 |
| [Target §§1–3](../overlap_adjoint_20261205/overlap_division_target_dec24.md) | 6936a3f4221a396b3ca9ba879d862c113940fb99 |
| [Trajectory (3)–(9)](../overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md) | 861e6c03a5bd8857304e336f339076d1115f7b58 |
| [Running (3)](../overlap_adjoint_20261205/overlap_occupied_running_dec24.md) | 52565373e8e22a80c3396679b6485691534042a8 |
| [Startup §§1–4](../overlap_adjoint_20261205/overlap_occupied_startup_dec24.md) | 71c4234fcddd2237c65bbe7ace0651e1700e4e4d |
| [Words (1)–(4)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md) | 72170af7001bbbb355ebe1409d7f09eb4df5b1f1 |
| [Square (1)](../overlap_adjoint_20261205/overlap_division_square_dec24.md) | d9abbdc1ba3f43b8fa719d4d302433128f12b480 |
| [Local (1)–(3)](../overlap_adjoint_20261205/overlap_division_local_dec24.md) | 4eaabd8fabdb19f3d377fe7701b94e11e091efe7 |
| [Sites §§1–4](../overlap_adjoint_20261205/overlap_division_sites_dec24.md) | 7f037e7b00c8360ffa27dfb527c7d95d375278cd |

The two changes in the bookkeeping build on OpenAI Dot's
[threshold marks](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ce4ffef1fb6f2033d7b5f3c6d220abecf8973508/n1/research/overlap_adjoint_20261205/D01-STARTUP-energy-threshold-source-tail-native-dec27.md)
(blob 0571023417302a24cf8ac6c4105f4a648dc3bd91) and
[charged radii §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/45ccfa786fcd52f26c6ec7d658556273c7a2aee5/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/D01-charged-radius-scalar-spectators-and-rank-one-strong-action-guard-dec27.md)
(blob 969b3eece7bcb65b2e4efabdaa95399b0d011f68).
The first note for generic failed plaquettes reserves less than
three quarters of the action. We give the stronger estimate on the
specified subset below. No source bound is inferred from the ledger.

Write $\mathbb E_0$ for expectation with the original probability
proportional to $p_0\,d\mu$, $p_0$ the empty Majorana coefficient,
$d\mu$ the gauge product. On $p_0>0$ put
$$
 K=D^{-1}-I,\qquad H=D^*D,\qquad C=H^{-1}=I+K^*K .
$$
Here $D$ is the half-overlap of [Action §1](gap_overlap_action_dec28.md).
$K$ is skew-adjoint and odd in chirality.
By Words the normalized centered two-slot source-order coefficient
is $K C_{\rm spin}^{-1}$
with the fixed signed spin permutation. For one row of each
chirality in Square (1), the singleton paired expectations vanish on
this stratum. Hence the sum of the four squared centered word
coefficients is $2p_0 P(\{1,2\})$. Dividing by $p_0$ there
bounds $p_0|K_{ij}|^2$ by twice the positive paired coefficient.
Taking the colour sums of Sites increases the upper bound.
The latter coefficient is nonnegative on the singular strata as
well. There is no prescription to invert $D$ on those strata.
We use fine slot indices $i,j$ and the periodic maximum distance
between their sites.

## 2. Reserving a fraction of certain large plaquettes

Keep the original startup threshold and denote by $E$ the event
requiring $k$ distinct faces to pass lower action thresholds
$S_p\ge s_p\ge(20t)^2/2$. For $k=0$ this is the unrestricted
event. Put $s=\sum s_p$, $\theta=3-2\cdot10^{-9}$.
The bounds used below are
$$
 \begin{split}
 \mathbb P_0(E)&\le B(k,s),\\
 \mathbb E_0[{\bf1}_E |K_{ij}|^2]&\le
       B(k,s)(1+\operatorname{dist}(i,j))^{-2\theta},\\
 B(k,s)&=\exp\{-0.97 z s+
                 C_1(k+2)\log((k+2)y)\}.                       \tag{1}
 \end{split}
$$
The constants include the fixed terminal period. In particular
there is no independence assertion for the required faces.

Use one commuting square-zero variable per specified face, with
charge zero. Assign it to a fixed incident vertex. In the exceptional
packing of Startup (1), multiply the entry whose assigned flag
set contains this vertex by $1+\xi_p{\bf1}_{S_p\ge s_p}$.
When the indicator is nonzero this vertex is an actual flag and is
assigned exactly once. When it is zero the marking does nothing.
The face lies in the tested incident halo. The entry has the
exceptional value norm of Local §1. On any occurrence with nonzero
indicator the four incident vertices are flags in the joined group.
Equivalently one may insert the marking at the failed plaquette
before grouping and retain it on the packing entry. These
predicates are held with the existing failed rows. No derivative
of this additional indicator is taken and no regular coefficient
acquires a discontinuity.

For each such face with its indicator true, the available residual
in Startup §2, after reserving the marked exponential, is at least
$$
 r_p^2/2-b_f t r_p-0.97s_p
 \ \ge (0.015-1/160)r_p^2\ >0.008r_p^2.
$$
Here $b_f<1/8$, and $r_p\ge20t$. For unselected failed faces
retain $3r_p^2/8$ as before. Thus a group of $m_f$ flags
has residual gain at least $0.008 z t^2 m_f/4$, using distinct
failed faces. This is a fixed positive multiple of $S_y^2 m_f$.
It absorbs all group, collar, support and summation costs of
Startup §§3–4 after a common delay. At most a fixed multiple
of $m_f$ selected faces occur there. Expanding all their
variables costs at most another $2^{O(m_f)}$ besides the
reserved price. Each face is charged once, including when
several are assigned to one vertex.

In Sites (4) use for such a variable the initial radius
$$
      y^{-10^{-9}}\omega_p\,\exp(0.97 z s_p).
$$
The preceding bound allows it with the same small per-label
allowance as in Sites §2. The unmarked coefficient, occupation
word and parameters are unchanged. Use zero or two additional
bilinear labels of Sites §1 and their original initial radii.
The empty list of bilinears gives probability, and for the pair
use §1 above.

## 3. Preserving the distance between the two charged sites

Here is the radius argument for this special case. It matters when
the faces to be marked are very close to the charged slots, or
contain the slots. Take $\omega=1/(k+2)$ for every label.
The sum over **all** labels in Sites (2) is then at most one at
every age, since $\lambda=3-10^{-9}>\theta$.
Scalar labels have length zero. For the two bilinears choose the
same length $\ell\le N$ by Sites (7), using only their mutual
distance for the separation requirement.

At each step track the full specified-label norm $U_j$ of Local (1)
for each of the two charged labels. For the zero-charge variables
track these norms on the restriction with no charged variables.
The restriction is autonomous by the disjoint union rule in Local §1.
Together the tracked norms count every nonempty entry at least once.
They thus bound the hit norm needed in Local, including marks with
both types of labels. More explicitly the sum of the allowances in
Sites (5) is at most $C_h y^{-10^{-9}}L^{-(\lambda-\theta)r}$
at age $r$. Even this full sum suffices for the hit bound since
the comparison parameter at the current step is at most $y$.
Startup and the first raw push are as in Sites §2 with the changed
scalar radii from §2 above.

With no bilinear a radius never grows. With exactly one, every
term has charge two modulo four, regardless of the number of
scalar marks. There is no extracted scalar. Grow that one radius
by $L^\theta$ until its specified age and use Local (2), which
already sums the whole incoming label set at the named label.
With both bilinears the connected output support contains the
two parent sites, even for a scalar to be extracted. The traversal
in Sites (6) applied only to these two sites pays the remaining
growth of both radii out of the spare exponent $A-1$. Indeed
when $1\le r\le\ell$, the parent separation is at least
$K_* b_N L^{\ell-r}/2$ for the fixed large distance constant $K_*$
of Sites. Hence a cover of $n$ balls has
$2L^{\ell-r}\le C n/K_*$. Taking $K_*$ large after $A,L$
gives $2\theta(1+\ell-r)\log L\le(A-1)n$.
The other marked sites do not enter this distance comparison.
The cumulative contraction in Local (2) at each step is at most
$L^{-\lambda}$ with the delays of Sites.

Consequently the per-label induction and extraction at final
radii in Sites §3 apply. Summing the allowances over all ages
costs a bounded geometric sum. As in the last paragraph of
Sites §3, the terminal estimate with the same unmarked deficit
costs at most $\exp(C_2 V_0+C_3(k+2))$ before removing radii.
The inverse initial factors cost at most
$((k+2)y^{10^{-9}})^{k+2}\exp(-0.97 z s)$.
The two further factors $L^{-\theta\ell}$ give the distance
power of (1) up to a polynomial in $b_N$ and a fixed period
constant, since the fine side is $n_0(i)L^N$ with $n_0(i)$ fixed.
This proves (1) in the range of the inputs of §1. The argument
also gives the same bounds for the normalized scalar integral and
positive two-label coefficient before restricting to $p_0>0$.

## 4. High-action boxes

Let $n$ be the fine side, $n\asymp a^{-1}$, and for each fine
slot $j$ let $B_j$ be a deterministic box containing its site, of
radius bounded by $C_4 R$, where
$$
        1\le R\le \operatorname{poly}(x),\qquad R^4 t^2=o(1).
$$
Allow also all faces meeting that box. Use the event
$$
       A_j=\left\{\sum_{p\ {\rm meeting}\ B_j} S_p>7.30\right\}.
$$
The same argument permits any deterministic face set in the
enlarged box. For one box, faces with $r_p<20t$ contribute
$o(1)$ in total. For all sufficiently large cutoffs the
remaining faces on the event have action sum greater than $7.29$.
Round their individual actions down in steps
$1/(z(M+1))$, where $M$ is the number of candidate faces,
retaining at least $(20t)^2/2$ for a selected face by taking
the maximum with that threshold. Thus the lower sum is at least
$7.28$ eventually. The number of choices, including absence of
a face, is at most $\exp(O(M\log x))$. Here $M=O(R^4)$
and $M\log x=o(x)$ by the startup growth of $S_y$.
For two boxes with disjoint face sets use the union of both
lists, summing each required price once.

Let $J$ denote one or two indices with disjoint required face
sets, $A_J=\bigcap_{j\in J} A_j$. By positivity, (1), and
$0.97\cdot3\cdot7.28/\pi^2>2.12$,
$$
 \begin{split}
 \mathbb P_0(A_J)&\le C_5 a^{p|J|},\\
 \mathbb E_0[{\bf1}_{A_J}|K_{ki}|^2]
   &\le C_5 a^{p|J|}(1+\operatorname{dist}(k,i))^{-2\theta},
       \qquad p=2.12 .                                          \tag{2}
 \end{split}
$$
All combinatorial costs and the logarithmic overhead in (1)
are absorbed in the strict margin. Neither slot $k,i$ is required
to lie in a marked box. For overlapping boxes use just one event
for an upper bound.

## 5. An adaptive positive inverse estimate with both events

Suppose $g$ is any measured spinor, possibly depending on all
links and auxiliary randomness with the original gauge marginal,
such that
$$
        |g_j|\le a^2 P(x){\bf1}_{A_j}
$$
with a fixed polynomial $P$. Then at the same cutoff
$$
 \mathbb E_0\langle g,Cg\rangle
 \le P_1(x)\left[a^p + a^{2p-2(4-\theta)}\right]=o(a^2).        \tag{3}
$$
This bound includes the total inverse square, with no restriction
to a spectral shell. It needs no derivative of $g$ and no
preselected singular vectors.

Indeed the identity part is bounded by $C a^4 n^4 P(x)^2 a^p$.
Expand the square $\|Kg\|^2$ with output $k$ and inputs $i,j$.
Write $\rho_{ki}=(1+\operatorname{dist}(k,i))^{-\theta}$.
On the joint event use Cauchy–Schwarz for $K_{ki}$ and $K_{kj}$
with that **same joint event in both factors**. By (2) the
expectation after removing the two source envelopes is bounded by
$$
  C_5\rho_{ki}\rho_{kj}
  \begin{cases}
    a^p &\operatorname{dist}(i,j)\le 4C_4R+4,\\
    a^{2p} &\operatorname{dist}(i,j)>4C_4R+4 .
  \end{cases}
$$
For nearby inputs $\sum_k\rho_{ki}\rho_{kj}\le C_6$ since
$2\theta>4$. There are $O(n^4R^4)$ such input pairs.
For distant inputs enlarge the sum to all pairs after applying
the two-box estimate. At fixed $k$,
$\sum_i \rho_{ki}\le C_7 n^{4-\theta}$ by four-dimensional
annulus counting. The cost is thus $O(n^{4+2(4-\theta)})$.
Both sums carry $a^4 P(x)^2$. This proves (3), since
$2p-2(4-\theta)>2.23$. Requiring only one event for all pairs
would lose the margin.

The estimate pays the large-action component in the cell
decomposition. It says nothing on its own about a general
renormalized source without the event restriction, the limit of
the pair at physical separation, or the energy spectrum of the
reconstructed sector.
