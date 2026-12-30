# Two changed ends and one positive reading per row

[Results](README.md) · [Singular spaces](levels.md) · [Cutoff passage](passage.md)

## 1. Use the original source to read the cost

For any row $u$ define the nonnegative quantity
$P_m(u)=m\|uK\|_2^2$. For a chiral line $\ell$ with row $u$,
[`original_paid`](SeaPairRead.lean) proves

$$
 \operatorname{fieldKet}_{U,m}(\operatorname{pairedBra}[\ell])
     = p_m(U)(1-m)P_m(u).
$$

The proof applies the actual occupied creation and removal maps,
including the order of the partner and the prescribed sign of the
line. The raw inverse reading contains a unit contact. The centred
two-letter bra cancels exactly this contact and leaves $1-m$.
Thus the original normalized gauged integral of the paired bra is
$(1-m)\mathbb E_\mu P_m(u)$. To read the cost from this source by
division one needs $m<1$. All bounds expressed directly in $P_m$
remain valid at $m=1$.

The [absolute sum estimate](SeaTotal.lean) keeps $uK$ together and
uses the projection of both rows before Cauchy–Schwarz,

$$
 \sum_x |e_x(K;u,v)|\le\|uK\|_2\|v\|_2,\qquad
 \sum_x |e_x(1;u,v)|\le\|u\|_2\|v\|_2 .
$$

When the moving rows on the original link space are measurable and
almost surely bounded with $\|v\|_2\le B_v$,
[`paired_variation`](SeaAverage.lean) proves integrability and

$$
 \mathbb E_\mu\sum_x|e_x(K;u,v)|
 \le B_v\sqrt{\mathbb E_\mu P_m(u)/m}.
$$

## 2. Compare the marked lines and leave the other contacts alone

At each draw write $r_i$ for the shifted physical row and $t_i$
for its comparator. Set $d_i=r_i-t_i$ and
$J_i=\|d_iK\|_2+\|d_i\|_2$. The finite index type $I$ can distinguish
incidences even if their physical rows coincide. Assume

$$
 \|r_i\|_2\le A,\quad \|t_i\|_2\le R\le A,\quad
 |w_{ij}(x)|\le L,\quad \gamma|w_{ij}(x)|\le d(x)
$$

for all pairs and $x\in[0,1]$, with $\gamma>0$.
Use the same decision on the fine term for each side of a comparison.
For the spectral sum with masses $M_x$ from [the level calculation](levels.md),
[`change_both`](SeaReplace.lean) and [SeaDisplay](SeaDisplay.lean) give

$$
 \begin{aligned}
 \sum_x |w_{ij}(x)|\,|M_x(r_i,r_j)-M_x(t_i,t_j)|
 &\le L\left[J_i\|r_j\|_2+J_j\|t_i\|_2\right]\\
 &\le 2LA\sum_{i'\in I}J_{i'}=:\mathcal E .
 \end{aligned}
$$

Bilinearity changes the first row against the original second row,
then the second against the new first. Skewness transfers the latter
change to the first slot for the absolute sum estimate. This accounts
for the factor two even if both ends have the same index. The formula
compares the spectral terms alone. The intact line, its incident
contacts and the prescribed birth are fixed throughout.

## 3. Integrate against the same sea

For the joint history put $\bar P_i=\int P_m(d_i)\,d\mu$.
The fixed-stage estimate $\|d_iK\|_2\le(A+R)/m$ gives integrability
of $P_m(d_i)$, using the moving-projector calculation for measurability.
The probability inequality $\int\|d_iK\|_2\le\sqrt{\bar P_i/m}$
then gives [`error_total`](SeaStage.lean)

$$
 \int\mathcal E\,d\mu
 \ \le\ 2LA\sum_{i\in I}
       \left(\sqrt{\bar P_i/m}+A+R\right).
$$

[SeaChange](SeaChange.lean) checks this for any measurable difference,
and identifies $P_m(d_i)$ with the signed compulsory pair when that
difference is chiral. Crucially the changed row is formed **before**
the norm and before the sea integral. No estimate here bounds
$\bar P_i$ by a rapidly decaying sequence. A separate proof for the
chosen physical comparison must supply that input.

For the intact line, assume in addition an almost sure bound $C_0$
on the absolute value of the sum of incident contacts and birth.
The raw inverse costs $A^2/m$ by the whole-space bound, with its
fine contact included once. Thus $|Q_{ij}|\le A^2/m+C_0$.
[SeaSizes](SeaSizes.lean) propagates this bound to any fixed degree.
[SeaEnvelope](SeaEnvelope.lean) separately keeps the sum of the norms
of the intact signed subwords for the estimates which need only a
first moment of those subwords.
