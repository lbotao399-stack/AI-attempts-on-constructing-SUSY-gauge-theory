# A basis adapted to every dimension bound

The main algebraic result is [`basis_law`](Result.lean#L52). It concerns the entire
space of classical labels taken modulo equality on all smooth inputs.
No quotient by a measured null space or by field equations is used.

## The index of a column

Write $E_d$ for `Label.dim d`. With the notation of
[the translation construction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02c0d9340bb75b56cd318cea21ff90b0130956fb/n1/research/mass_gap_u05_total_jets_20261231/Columns.lean#L88), put

$$
 C_n=E_{n+1}+\sum_{\mu=0}^3 D_\mu E_n,\qquad
 B_n= E_{n+2}\cap\ker q_n .
$$

Use any [splitting](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02c0d9340bb75b56cd318cea21ff90b0130956fb/n1/research/mass_gap_u05_total_jets_20261231/Splitting.lean#L62) $q_n$ onto $C_n$
fixing $C_n$ and respecting all axis reflections and parity. Such
splittings exist. The fresh inputs $B_n$ complement $C_n$ inside
$E_{n+2}$. They have [`finite_inputs`](Independence.lean#L29) by inclusion. Take their
[`frame`](Independence.lean#L37) with indices [`Node`](Independence.lean#L33) and denote its vectors in the
full space by $e_{nj}$, the [`origin`](Independence.lean#L45) fields.

A [`Column`](Independence.lean#L42) consists of a level $n$, index $j$ and an [`IndexList`](Isolation.lean#L90)
$\gamma$ of nondecreasing directions with repetitions. Its [`vector`](Independence.lean#L48)
and [`degree`](Independence.lean#L51) are

$$
 v_{nj\gamma}=\operatorname{reverseD}(\gamma)e_{nj},
          \qquad d(n,j,\gamma)=n+2+2|\gamma|.
$$

There is a cyclic change of index between stored profiles and
derivatives. In [the original convention](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02c0d9340bb75b56cd318cea21ff90b0130956fb/n1/research/mass_gap_u05_total_jets_20261231/Derivatives.lean#L132)
$D_\mu$ uses direction $\mu-1$ in $\mathbb Z/4$. The operation
[`more`](Independence.lean#L53) inserts $\mu-1$ in sorted order. Indeed [`minus_D`](Isolation.lean#L100)
reads a head $a$ as $-D_{a+1}$. Thus
$D_\mu v_c=-v_{\mathrm{more}(\mu,c)}$ by [`D_vector`](Independence.lean#L61), with a
cost of two by [`more_degree`](Independence.lean#L56). The upper bound on the weight
of each column follows by induction, [`reverse_level`](Isolation.lean#L104) and
[`vector_level`](Independence.lean#L65).

## Separating one column from every other column

To pick out one weight the proof constructs a special *coefficient*
assignment. Start from [normalization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/63eaab22c191b954bb02cd77bf0eb43920104d00/n1/research/mass_gap_u05_gauge_jets_20261231/Exactness.lean#L73)
on the independent fields. At level $m$ retain it, at every other
level prescribe the [`zero_seed`](Isolation.lean#L61). Use [simultaneous extension](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/63eaab22c191b954bb02cd77bf0eb43920104d00/n1/research/mass_gap_u05_gauge_jets_20261231/Exactness.lean#L62)
to obtain [`isolate`](Isolation.lean#L68). The seed at index $m+1$ in that recursion
controls $B_m$. The result is derivative compatible. On $B_m$
the empty profile has a raw representative of the given label,
and the remaining profiles vanish. On all other $B_n$ the whole
table vanishes.

For this calculation we can choose any trajectory. [`exampleTr`](Isolation.lean#L28)
takes $a_N=1/(N+2)$, physical side $2(i+1)$, even lattice size
$2(i+1)(N+2)$, $\beta=(3/\pi^2)\log(N+2)$ and mass zero.
Only its coefficient table at $(0,0)$ is read. There is no integral
or large-volume calculation on this auxiliary trajectory.

The negative sign in [`minus_D`](Isolation.lean#L100) cancels the one in the compatible
table. On a sorted list [`put_head`](Isolation.lean#L92) recovers the original head.
Hence [`reverse_table`](Isolation.lean#L112) sends the empty profile with value $P$
to the single profile $\gamma$ with the **same** value $P$.
Evaluate one profile and apply [the raw retraction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02c0d9340bb75b56cd318cea21ff90b0130956fb/n1/research/mass_gap_u05_total_jets_20261231/Recovery.lean#L41).
This gives a linear [`entry`](Isolation.lean#L129) on the full label space with

$$
   L_{m\gamma}v_{nj\eta}
    =\begin{cases} e_{mj}& n=m,\ \eta=\gamma,\\
                    0 & \text{otherwise} .\end{cases}
$$

The two cases are [`entry_at`](Isolation.lean#L133) and [`entry_zero`](Isolation.lean#L144), combined in
[`separated`](Isolation.lean#L151). Compose with a linear extension of the chosen
coordinate of $B_m$. This is a dual functional for a single
column against **all** other levels and profiles, [`dual_exists`](Independence.lean#L74).
Applying the functional to a finite linear relation proves
[`independent`](Independence.lean#L100). Neither injectivity of the interacting limit
nor completeness of some finite collection of probes enters.

## Spanning with the sharp weight

Suppose $(L_d)$ is an increasing chain of subspaces that contains
$B_n$ in $L_{n+2}$ and is closed under $D_\mu$ with cost two.
Then $E_d\subset L_d$ by [`propagate`](Basis.lean#L33). For $d<2$ there is no
label. At $d=n+2$ write $V=(V-q_nV)+q_nV$. The first term is
fresh and the second is a sum of a field of weight at most $n+1$
and four derivatives of fields of weight at most $n$. This gives
the induction without a choice of a unique decomposition of $q_n V$.

Take [`partialSpan`](Basis.lean#L56) of the columns [`within`](Basis.lean#L53) each weight limit.
It is increasing by [`partial_mono`](Basis.lean#L59), contains the fresh inputs
by [`partial_inputs`](Basis.lean#L65) and obeys [`partial_step`](Basis.lean#L80). The reverse
inclusion uses the upper weight bound from the first section.
This proves [`filtered`](Basis.lean#L91) and then [`spanning`](Basis.lean#L103) on the whole space.

The resulting [`basis`](Basis.lean#L111) has [`basis_apply`](Basis.lean#L114) and the finite expansion
[`decompose`](Basis.lean#L143). By [`coordinates`](Basis.lean#L117), $V\in E_d$ if and only if every
index with nonzero coefficient has degree at most $d$. In particular
each column first appears in its stated degree, [`sharp`](Basis.lean#L137).
Under differentiation its coordinates are the negative of the
embedding along [`shift`](Basis.lean#L155), by [`differentiate`](Basis.lean#L165). Inserting one
fixed direction is injective even with multiplicities. The support
is exactly the image in [`support_D`](Basis.lean#L180). Consequently [`strict_level`](Basis.lean#L184)
gives, for any one of the four directions,

$$
               D_\mu V\in E_{d+2}\quad\Longleftrightarrow\quad V\in E_d .
$$

For example, a cancellation which would lower the weight of the
derivative of a nonzero top component is impossible. This statement
concerns the smooth quotient before taking any physical limit.
