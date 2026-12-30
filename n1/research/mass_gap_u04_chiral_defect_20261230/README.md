# Chiral mismatch and a determinant of fixed activity degree

The small-mass cost of a centered word can be read from the nullity of **one bordered matrix**. It retains the original mass-dependent contact. The resulting bound allows a comparison of fixed degree even as the lattice grows.

These are finite statements for the original even antiperiodic adjoint overlap regulator. The proofs include the sharp power of the mass, the original integral, the exact low count with multiplicities and the large-index tail. **The uniform bound on the new positive ratio is open.** This is a U04, U12 and U13 supplier in #305. It claims no change in score.

## A bound for each centered read

Fix a background $U$ of nonzero original density, $0\le m\le1$, $b>0$, $m\le b$, and define
$$
 A_m=C Z_m,\qquad Z_m=mI+(1-m)D,\qquad
 F=(F_i)_{i=1}^k,\qquad W_m=\mathrm{berezin}(U,m,\mathrm{centered}([F_i]_i)).
$$
Let $\sigma_1\le\cdots\le\sigma_N$ be the singular values of $A_m$ with repetitions. For rows of integer chiralities $s_i\in\{-1,1\}$, a valid choice of $d$ is
$$
 d=\left|\nu(U)-\sum_i s_i\right|,
$$
where $\nu$ is the actual signed overlap index. Arbitrary rows permit $d=0$. More generally use **any** integer from zero to the [border nullity](defect.md) inclusive. Set $q=k+d$. Then
$$
 |W_m|^2\le
 \left(\prod_i\frac{|1-m|\,\|F_i\|_2^2}{b}\right)
 (m/b)^d
 \prod_{j\le q}\max(b,\sigma_j)\prod_{j>q}\sigma_j .
$$
The first product over singular values stops at $N$ if $q>N$. Only the smallest $q$ can be raised. In particular a massless word with more zero slots than rows vanishes. No vacuum division, frame regularity, inverse on a zero mode or global ordering at a crossing is used. [Lean proof of the optimized estimate](WardDefectLimited.lean) · [Chiral specialization](WardDefectArray.lean).

## A continuous comparison of the same degree

Use a positive integer $p$ and set
$$
 R_{p,q}(b)^{4p}=\sum_{\substack{S\subseteq[1,N]\\|S|\le q}}
 b^{2p|S|}\prod_{i\notin S}\sigma_i^{2p},\qquad
 Z_{p,q}(b)=\int g_\beta(U)R_{p,q}(b)\,dU.
$$
The degree counts powers of $z$ kept in $\det((A_m^\dagger A_m)^p+zI)$ at $z=b^{2p}$. It does not count the dimension of that determinant. The nonnegative root $R_{p,q}$ dominates the square root of the optimized spectral product and is bounded by the full [ordinary soft weight](../mass_gap_u04_actual_ward_gram_20261230/filter.md). At degree zero it is exactly the absolute vacuum. [Finite interpolation](comparison.md) proves continuity through ties. [Original normalized reads](WardDefectOriginal.lean) use the unmodified vacuum integral as denominator.

## Fixed-degree estimates of the population and index

Write $N_h=\#\{i:\sigma_i\le h\}$ and let $\mathbb E_m$ use the actual positive sea probability at $m>0$. With $0<h\le b/4$, the [closed-count theorem](WardDefectObserved.lean) gives
$$
 \mathbb E_m\!\left[N_h^2\mathbf1_{N_h\ge4}\right]
 \le 16(h/b)^2\,\frac{Z_{p,8p}(b)}{Z_m}.
$$
Here $Z_m$ is the original sea total. At least $|\nu|$ singular values equal $m$. With $h=m$ one obtains the [exact index exception](WardDefectFar.lean)
$$
 \mathbb E_m[\nu^2]\le
 16(m/b)^2\,\frac{Z_{p,8p}(b)}{Z_m}+4\,\mathbb P_m(|\nu|=2).
$$
The extra term is shown separately because the Lean input proves index evenness. The written [A09 collar argument](../overlap_adjoint_20261205/nonabelian_center_index.md) at zero twist gives divisibility by four subject to its own inputs. The Lean specialization that removes the exception explicitly takes this divisibility as a hypothesis.

[Proof of the moment bound and sharpness](population.md) · [Use at the physical radius and remaining work](physical.md) · [Strict replay and tests](replay.md)

## 中文摘要

在原始伴随重叠格点上，手征性总和与带符号指标相差 $d$ 时，未除真空的中心化有序词得到额外因子 $(m/b)^{d/2}$。有 $k$ 行插入时只需要抬升至多 $k+d$ 个最小奇异值，未使用的低模仍带原有权重。按活动次数截断正行列式比较量并保留重数，可用固定次数 $8p$ 控制低模数和大指标的二阶矩。原始概率下指标为正负二的贡献单独保留。无扭曲情形若采用文献中的四整除结论，这项消失。截断比较量相对原始真空积分的一致上界仍待证明。
