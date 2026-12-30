# A single determinant for the actual centered read

The [native centered word](../post100_actual_physical_source35_20261230/B7/contact-evaluator/XuGap/ActualFilledCenteredNative948.lean) subtracts fine contacts on the **original** adjoint overlap lattice. Its expansion has many terms. Their signed sum has one determinant formula. This gives a unit-constant estimate and a massless index selection rule even on backgrounds where the vacuum vanishes.

Take any even positive side in lattice units, mass $m\ge0$ and $k$ complex slot rows $F_i$ in the specified order. Write $C$ for the U01 charge matrix, $D$ for overlap, $Z=mI+(1-m)D$, $A=CZ$ and
$$W_m(F)=\mathrm{berezin}(U,m,\mathrm{centered}([F_1,\ldots,F_k])).$$
On the support with $g_\beta(U)\ne0$ the main Lean results give the following.

* [Exact square](WardContactBorder.lean) in the complex field
  $$ W_m(F)^2=\det\begin{pmatrix} A&F^T\\F(Z-I)&0\end{pmatrix}
     =\det\begin{pmatrix}A&F^T\\-F&FCF^T\end{pmatrix} .$$
  The second equality is [a shear](WardContactOrdering.lean). Neither matrix involves an inverse. The first identity also holds with both sides multiplied by $g_\beta^2$ on **all** backgrounds.
* [One charge per row](WardContactBound.lean). For $t>0$, positive integer $p$ and the singular values of $A$ with multiplicity,
  $$ |W_m(F)|\le
   \left(\prod_j\max(t,\sigma_j)\right)^{1/2}
    \prod_i \sqrt{|1-m|/t}\,\|F_i\|_2
   \le \rho_{p,t}\prod_i \sqrt{|1-m|/t}\,\|F_i\|_2,\qquad
   \rho_{p,t}=\prod_j(\sigma_j^{2p}+t^{2p})^{1/(4p)} .$$
  This also bounds the product of centered blocks whose **different blocks** have disjoint sites. Inside a block all contacts are retained.
* [Actual index](WardContactSelection.lean). Let $\Gamma$ denote chirality and $F_i\Gamma=s_iF_i$ with integer $s_i$. At $m=0$ a nonzero read requires $\mathrm{indexValue}(U)=\sum_i s_i$. The sign is fixed by the existing overlap index. There is no divisibility assumption.
* [Normalized original integral](WardContactIntegral.lean). If the [same weighted first moment](../mass_gap_u04_actual_ward_gram_20261230/profile.md) used for ordinary linear rows holds to $t=a$, then for $0\le m\le1$ every continuous array of up to $k_0V$ physical rows of physical length $\le L$ has centered normalized read at most $(e^{rC_0/2}L^{k_0})^V$, for $L\ge1$. The array may inspect the entire gauge configuration. Here $V$ counts physical cells and $C_0$ is the moment constant per cell.

## Scope

The determinant, estimate, selection rule, and finite integrability are proved under the stated regulator and row hypotheses. The uniform weighted moment remains an input. At an interacting cutoff a trace bound at $a$ can be stronger than what particular charged fields need. No claim is made that its pressure stays bounded. Uniform composite dictionaries, the B6 cell estimate for every physical label, the full history remainders and the mass gap remain open.

[Signs and ordered reads](signs.md) · [Determinant and costs](determinant.md) · [Selection](selection.md) · [Physical use and limitations](physical.md) · [Source pins and replay](replay.md)

## 中文摘要

对原始伴随重叠格点的有序插入，先按已有定义减去细格点接触项，再计算未除真空的 Berezin 系数。这个系数的复数平方等于一个加边行列式。用行变换保留全部接触项，可得到常数为一、没有配对数损失的估计。零质量时若每一行有确定手征性，则非零系数要求手征性之和恰好等于原始重叠指标。即使真空 Pfaffian 为零也成立。相互作用测度下的一致谱矩估计和全体物理复合场的识别仍待证明。
