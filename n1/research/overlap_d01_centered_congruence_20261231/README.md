# A single row transformation for centered overlap words

[Lean entry](SeaSquare/Result.lean) · [Proof](PROOF.md) · [Inputs and limitations](SOURCES.md) · [Reproduction](REPLAY.md)

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Supplemental adjoint overlap D01.2. Operator Shaoyang Guo (guoshaoyang-pku), assisted by GPT-6.3 Astra. 31 December 2026.

This note identifies a centered matching sum with an ordinary occupied field word **on the same gauge field**. The change of rows acts on both ends, is independent of mass, and is contractive. It gives a value and a variation bound at zero without dividing by a vanishing Pfaffian. A rank test then removes a spectral restriction entirely, including when a large low eigenspace contains many invisible directions.

## A literal field representation

Use the original full adjoint overlap $D$, charge $J$, native height projections $E_c$ for $D^*D=c^2$ and positive mass $0<m\le1$. Put

$$
H=1-D,\qquad A_m=(D+mH)^{-1},\qquad K_m=A_m H,\qquad z_c=\sqrt{1-c^2}.
$$

On the support of the gauge density form one matrix

$$
C=\sum_{c<1} E_c\frac{H+z_c\,1}{\sqrt{2z_c(1+z_c)}} .
$$

The sum ranges over distinct native heights. Set the summand at height one to zero. The [square identity](SeaSquare/Square.lean), [charge symmetry](SeaSquare/Charge.lean) and [norm computation](SeaSquare/Isometry.lean) give

$$
C^2=H,\qquad C^\top J=JC,\qquad CC^* E_c=z_c E_c,\qquad \|fC\|\le\|f\|.
$$

For a tuple $p$ of $2d$ independently chosen heights, insert the rows $f_j C E_{p_j}$ into the original unnormalized occupied field word. Denote this number by $W_p(m)$. At positive mass it equals the original vacuum Pfaffian $p_m$ times the entire ordered expansion with lines

$$
B((f,c),(g,e))=\mathbf 1_{c=e}\,f E_c K_m(-J)g^\top .
$$

The convention for the order of the two arguments is the one in [the contact recursion](../overlap_d01_ordered_roster_20261231/SeaRoster/Expansion.lean). This equality holds before integration. The resulting value at zero is unique by continuity. It can be calculated directly by the occupied word at zero. At overfull tuples the word vanishes, even when individual formal contractions diverge. For unchanged rows, summing all tuples gives the single unprojected word on $f_j C$.

## Integrated path theorem

Use [the original frame and singleton hypotheses](../overlap_d01_ordered_roster_20261231/README.md) with the same measure $\mu$, gauge factor $g$, upper mass $0<t\le1$, $Z_t>0$ and finite frame $(F_i)$. In particular

$$
\sum_i\|F_i\|^2\le D_*,\qquad
\int g p_t\sum_i\|F_iK_t\|^2\,d\mu\le PZ_t .
$$

Each row can be any synthesis of the frame with coefficient square sum at most one. All row choices and one complex multiplier of modulus at most one per tuple may depend jointly on the history and the whole tuple. They are fixed along the mass interval. Require measurability of the selected observable at each mass.

Fix $d=s+2$ and $b>0$. For the **restricted** sum take tuples with at least $2s-1$ slots of height $\ge b$ (all tuples if $s=0$). Write $Y(m)$ for the integral of their selected sum of $g W_p(m)$. Define

$$
M=(2s+3)!!\binom{s+2}{s}\,(D_*/b)^s D_* P,
\qquad V=5+2s\min(1,t/b).
$$

Then on the whole closed interval $[0,t]$,

$$
\sup_m |Y(m)/Z_t|\le M,\qquad
\operatorname{Var}(Y/Z_t)\le VM.
$$

Here variation is the supremum over finite ordered meshes. With $Z_t\le R Z_0$ and $P\ge0$, the moving-divisor bounds are $RM$ and $(1+V)RM$ for $Y(m)/Z_m$. The [mesh theorem](SeaSquare/Partition.lean) supplies a pointwise common bound even for different meshes for each tuple. No measurability of an uncountable choice of optimizing rows is inferred.

For the **full** sum the same fixed-divisor bounds hold under the following almost-everywhere condition on the original rows,

$$
\dim_{\mathbb C}\operatorname{span}\{F_i E_c\ :\ c<b,\ i\in I\}\le5 .
$$

This rank is invariant under changing the eigenbasis inside a height. The [necessity theorem](SeaSquare/Span.lean) is pointwise. Any nonzero omitted packet needs at least six independent projected rows. The [full theorem](SeaSquare/Closed.lean) applies to the signed sum at fixed labels. Arbitrary deletion inside the matching expansion can destroy this cancellation. For fixed rows independent of the labels, [original_centered](SeaSquare/Result.lean) proves the bound directly for the unprojected occupied word, and [literal_positive](SeaSquare/Result.lean) identifies its positive-mass endpoint.

At six slots $M=45(D_*/b)D_*P$ and $V=5+2\min(1,t/b)$. The actual interacting low rank or an integrated substitute for it is still required to conclude this full estimate in general. No change of score or trajectory is proposed.
