# One price per cluster of sites with strong local action

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, adjoint overlap D01.2.
Li Botao, human operator. Claude Opus 5.6 (Anthropic), author, 29 December 2026 UTC.
Input main ecdc918e3.

## 1. Statement

Use the setting, notation and hypotheses of
[Setting](../mass_gap_d01_paired_cell_sampling_20261229/setting.md),
[Variants §1](../mass_gap_d01_paired_cell_sampling_20261229/variants.md),
[Tilt](../mass_gap_d01_paired_cell_sampling_20261229/tilt.md) and
[Collision](../mass_gap_d01_paired_cell_sampling_20261229/collision.md).
In particular $M\ge2$ is the largest number of ordinary arguments,
$\delta=1/(64M^2)$, $V_b$ is the low space on one window with the
possible extra line of the mark, and $\lambda_j(V,A)$ is the $j$-th
eigenvalue of $\Pi_V\mathbf1_A\Pi_V$ on $V$, counted once per
quaternion line. Write
$$
   \mathcal H=H_1=\{x:U_x\ge S_1\}
$$
for the sites whose own microscopic neighbourhood $\mathcal B_x$ carries
strong action. Call them **hot**, and the other sites **cold**.

**Theorem.** Consider an event on which, for every ball $B$ of radius
$64h$ about a lattice site,
$$
      \boxed{\ \lambda_2(V_b,\,B\setminus\mathcal H)\le\delta\ }      \tag{1}
$$
and on which one of the following holds with $Q_N\le C_*$:

* (a) the inner target of Variants §1, with threshold $b/2048$, has
  positive plus dimension $R\le C_*$;
* (b) $\lambda_{Q_N+1}(V_b,\,B\cap\mathcal H)\le\delta$ for every such $B$.

Then [Setting (4)](../mass_gap_d01_paired_cell_sampling_20261229/setting.md),
[Transfer (4)](../mass_gap_d01_paired_cell_sampling_20261229/transfer.md)
and the physical comparison in Transfer §4 hold on this event, at every
order up to $M$.

There is no limit on the number of low lines carried by hot sites,
apart from the $C_*$ in (b) when the rank is large. They may sit in
one microscopic ball, or in many.

**Comparison with the earlier tests.**

* [Several (1)](../mass_gap_d01_paired_cell_sampling_20261229/several.md)
  asks for $\lambda_{2j}(V_b,B\setminus H_j)\le\delta/J_*^2$ for all
  $1\le j\le J_*$. Its line $j=1$ alone implies (1) here. Its line
  $j=J_*$ implies (b) with $Q_N=2J_*-1$ when $H_{J_*}$ is empty. When
  $H_{J_*}$ is not empty, Several §2 needs no test. So the event here,
  joined with $\{H_{J_*}\ne\varnothing\}$, contains the event of Several (1).
* [PR 1608](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1608),
  Sampling §1, allows at most two lines in each microscopic ball and
  states that three are not covered in general. That limit is not needed.
  See §6.

**Why.** Collision (1) charges one price for every two lines in a
cell. This is right for lines at unrelated positions, where each close
pair costs $a^{-2}$ in the position sum. But $n$ lines within
polynomially many lattice spacings of one another have only one free
position. Their whole sum costs $a^{n-4}$ up to polynomials. This is at
most $a^{-2}$ for every $n\ge2$. One price $a^{17/8}$ is enough.

## 2. The position sum for clusters

Let $w_N\le P_N$ bound the distance in lattice units from $x$ to any
face of $\mathcal B_x$, and put $\ell_0=2w_N+4$. Then
$\mathcal B_x\cap\mathcal B_y=\varnothing$ if
$\operatorname{dist}(x,y)>\ell_0a$.

**Lemma.** Take $m\le M$ ordinary complete lines with sites
$x_1,\ldots,x_m$. Partition the indices into blocks whose sites are
separated by $\rho$ between blocks, $\rho^{-1}\le C_*$. In each block of
size at least two allow at most one *loose* index. Partition the other
indices of that block into nonempty *clusters* such that

* the sites of one cluster are within $M\ell_0a$ of one another;
* sites in different clusters are more than $\ell_0a$ apart;
* the first site of each cluster is hot.

Let $g\ge1$ be the total number of clusters. With $I=\varnothing$ or
the uncut mark $I=f$, and $P$ the original nonnegative complete-pair
coefficient,
$$
   \Big[q^m\sum_{\rm such\ lists}P(I,\mathbf e)\Big]
        \le C_*\,a^{g/8-2\epsilon(M+1)}\le C_*a^{1/16}.              \tag{2}
$$

**Proof.** For $I=f$ first use Collision (2). It appends one site $e_f$
with the factor $d_f^2$. Let $n\le M+1$ be the number of sites.

*Price.* At prescribed sites let $D_0$ be the union of $\mathcal B_x$
over the first sites of the clusters. These sets are disjoint, within a
block by the second condition and between blocks since
$aP_N=o(\rho)$. Collision §3 bounds the product of the $g$ indicators by
$a^{17g/8}Z_{D_0}$. Tilt (1) then bounds the bracket by
$$
  P_N\,a^{17g/8-2\epsilon n}\sum_{\mathbf x}a^{4n}\prod_i d_i^{-\alpha_i},
$$
where $\alpha_i=3-2\epsilon$ at ordinary sites, $\alpha_f=1-2\epsilon$,
and every $d_i\ge a$ is the clamped distance to the nearest other site.

*Arrows.* At a site of a cluster with at least two members use only
$d_i\ge a$. Every other site is a *single*: a cluster of one, a loose
site, the site of a block of size one, or $e_f$. Draw an arrow from
each single to its nearest site, ties going to the smallest index. As in
Collision §4 the only cycles are mutual pairs of singles. Members of
larger clusters have no arrow, which only removes cycles. Delete the
arrows of length at least $\rho$, at a cost $\rho^{-3n}$.

*Leaves and pairs.* Sum the singles that are not in a mutual pair,
leaves first. Each costs $O(1)$ since its exponent is below four, or
since it is free. A mutual pair containing $e_f$ has exponent
$4-4\epsilon<4$ and costs $O(1)$. A mutual pair of two ordinary singles
costs $Ca^{-2}$. Its two sites are closer than $\rho$, so they lie in
the same block. At most one of them is loose. Hence it contains a
cluster of one. The mutual pairs are disjoint. So their number is at
most the number $g_1$ of clusters of one.

*Larger clusters.* For a cluster of size $n_c\ge2$ one site is free and
the others have at most $(2M\ell_0+1)^4\le P_N$ positions each. The
cluster contributes at most
$$
 P_N\,a^{4n_c}\,a^{-4}\,a^{-(3-2\epsilon)n_c}
      =P_N\,a^{\,n_c-4+2\epsilon n_c}\le P_N\,a^{-2}.                \tag{3}
$$

The total exponent is at least
$$
 \tfrac{17}8g-2g_1-2(g-g_1)-2\epsilon(M+1)=g/8-2\epsilon(M+1),
$$
and $2\epsilon(M+1)\le1/128$ by the choice in Tilt. $\square$

The largest cost in (3) is at $n_c=2$. For $n_c\ge4$ no price would be
needed at all.

## 3. Frames with all hot lines designated

Take $V\subset V_b$ the inner target space with the possible extra line,
as in Variants §1, and the cores and common offset of
[Recovery §2](../mass_gap_d01_paired_cell_sampling_20261229/recovery.md).
For a core $C$ inside the tested ball $B$ use
$$
     U_C=\mathbf1_{C\cap\mathcal H}V\ \oplus\ \mathbf1_{C\setminus\mathcal H}V .
$$
It contains $\mathbf1_CV$. Its plus dimensions sum to at most
$2J_1(R+k)$. In the second summand take the left singular basis of
$\mathbf1_{C\setminus\mathcal H}:V\to U_C$ with one leading quaternion
line. Designate this *cold* line and **every** line of a chiral paired
basis of the first summand, the *hot* lines. Let $Q_C$ be the projection
onto the remaining frame lines. By (1) and min–max, for $v\in V$,
$$
     \|Q_Cv\|^2\le\lambda_2(V,C\setminus\mathcal H)\,\|v\|^2
              \le\lambda_2(V_b,B\setminus\mathcal H)\,\|v\|^2\le\delta\|v\|^2.
$$
This is Recovery (3). Allow a single visit anywhere in the frame of a
core, and require every coordinate of a repeated visit to be designated.
Recovery (4) bounds the loss by $M(M-1)\delta T^2\le T^2/64$. At least
$55/64$ of the squared norm is retained. Alternation removes repeated
complex coordinates.

## 4. Each side of the square

Apply [Packets (3)](../mass_gap_d01_paired_cell_sampling_20261229/packets.md)
to these lists, both members of one line in a core forming one double
label. On each positive side a core then supplies $k'$ *distinct* lines.
If $k'\ge2$ all are designated, and at most one is cold.

Fix the core assignment and the finite pattern: which labels are single
or double, and which are hot, cold or unrestricted. Sum the indices on
the two sides independently. As in Packets §2 and Several §6, positivity
and invariance under a paired change of basis allow the following.

* The sum over hot indices of one core is at most the sum over the
  physical paired basis on $C\cap\mathcal H$. No bound on their number
  enters.
* The cold line is one line per core. It is at most the sum over the
  physical basis on $C$.
* An unrestricted line in a core visited once is completed on $C$.

The physical sites determine their cores. On a side with a repeated
core, link the hot sites of each core at distance $\ell_0a$ and take the
connected components as clusters. A component of at most $M$ sites has
diameter at most $M\ell_0a$, and different components are more than
$\ell_0a$ apart. All their sites are hot. The cold line, if present, is
the loose index. Since $k'\ge2$ there is at least one cluster. After
summing over the finitely many set partitions this side is bounded by
the lists of the Lemma. A side with no repeated core has the separated
bound of Packets (2).

Combine the two sides exactly as in Several (6): the mark is on one side
only, and Cauchy–Schwarz is used on the same original integration. The
gain $a^{1/16}$ beats $L^{-u/4}$ with any allowed cost. So the restricted
norm is bounded by $C_*\widehat A_I$ with
$[\widehat A_\varnothing]\le C_*$ and $[\widehat A_f]\le C_*L^{-u/8}$.
Deleting any ordinary coordinates leaves an allowed list, as Transfer §1
requires.

## 5. Rank

Under (a), or below the rank threshold of
[Extension](../mass_gap_d01_paired_cell_sampling_20261229/extension.md),
the omitted form in Transfer (1) costs at most $G\sqrt{2J_1(R+k)}\le C_*$.
As there, words vanish if the kernel dimension exceeds $M+1$.

Under (b) use on each ball the $Q_N$ leading left directions on
$B\cap\mathcal H$ and the leading one on $B\setminus\mathcal H$. Orthogonality
to them on a union $A$ of $M+1$ balls removes at most
$\ell=2(Q_N+1)(M+1)\le C_*$ complex directions. On the rest
$$
   \|\mathbf1_Av\|^2\le2(M+1)\delta\|v\|^2\le\tfrac{3}{128}\|v\|^2 .
$$
So Setting (3) holds with $\nu=1/2$ on the broad minus space. The same
argument on the plus target leaves the trace at least $\nu^2(R-\ell)$ after
the old-ball deletions. From here follow Several §5 and Variants §2 with
this $\ell$ and $\nu$. Transfer §§1–4 then give the Theorem. $\square$

## 6. Other thresholds

The proof uses three facts about the hot set: one witness costs
$a^{b_0}$ with a fixed $b_0>2$, the witness faces lie within $P_N$ lattice
units, and Tilt (1) holds with the corresponding tilt. If
$2\epsilon(M+1)<b_0-2$, then (2) holds with exponent
$(b_0-2)g-2\epsilon(M+1)$.

In particular, *conditionally on Windows §1 of PR 1608*, one may take the
threshold $S_0=168/25$ and $b_0=2+1/64$. The exponent is then at least
$1/128$, which still suffices. Take $\mathcal B_x$ as there and
$\mathcal H=\{x:U_x\ge S_0\}$ with its face threshold.

**Corollary, conditional on PR 1608.** Conclusion (2) of its Sampling §1
holds if each small ball carries at most $C_*$ quaternion lines, in place
of two. Indeed Sampling §2 removes the unpaid small balls and leaves
$$
     \|(1-\textstyle\sum_i\Pi_{D_i})\mathbf1_BP_b\|\le\sqrt\delta
$$
with every $D_i$ supported on hot sites. Its proof does not use the number
of lines. Restricting the output to cold sites gives
$\|\mathbf1_{B\setminus\mathcal H}P_b\|\le\sqrt\delta$, that is
$\lambda_1(P_b,B\setminus\mathcal H)\le\delta$. The mark adds at most one
line to the range of $P_b$, so min–max gives (1). The same bound shows (b)
with $Q_N$ one more than the number of lines of all $D_i$ in $B$: outside
them the hot part of $P_b$ is at most $\sqrt\delta$ as well. Under the
second alternative of Sampling §1 every small ball is paid from the start.
Then no ball is removed and the balls need no mutual distance.

## 7. What is left

The Theorem says nothing about histories where (1) fails. There some ball
$B$ of physical size and a two-dimensional quaternion subspace of $V_b$
satisfy
$$
       \|\mathbf1_{B\setminus\mathcal H}v\|^2>\delta\|v\|^2
                         \qquad\text{for all }v\ne0\text{ in it.}     \tag{4}
$$
So **two** low lines have appreciable mass in one physical ball at sites
without strong microscopic action. With the threshold $S_0$ and
Concentration (1) of PR 1608, also conditional on that PR, a cold site
$x$ satisfies $\|\mathbf1_{B_r(x)}P_b\|\le C(r/R)^\alpha$ for the ordinary
low projection $P_b$. The mass in (4) carried by $P_b$ is then not
microscopic. It is spread over lengths beyond $R$ lattice units but
inside one ball of radius $64h$.

This is the intermediate-scale case. It was already listed as open in
Several, and it is still open here. The same count suggests its size. A
trap at scale $a_k$ needs one price better than $a_k^2$, for any number of
lines in it. I have not proved such a price. The large-rank case with more
than $C_*$ low lines on the hot sites of one ball is also left.

D01.2 stays open. No score change is proposed.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.
