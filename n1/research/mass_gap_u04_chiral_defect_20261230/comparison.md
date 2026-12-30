# A comparison that retains unused low slots

## Optimizing the threshold

Let $q=k+d$, $P=|1-m|^k(\prod_i\|F_i\|_2)^2$, $z=|W_m|^2$. The [previous inequality](defect.md) implies
$$ t^q z\le m^d P\prod_i\max(t,\sigma_i) $$
for every $t>0$ with $t\ge m$. On $0\le m\le1$ the actual [normal matrix identity](WardDefectFloor.lean)
$$ A_m^\dagger A_m=m^2 I+(1-m^2)A_0^\dagger A_0 $$
gives $\sigma_i\ge m$. Fix $b\ge m$ strictly positive.

* If at most $q$ values are strictly below $b$, take $t=b$.
* Otherwise [choose](WardDefectChoose.lean) a set $S$ of $q$ lowest indices and let $t_0$ be the smallest value **outside** $S$. Thus $m\le t_0<b$. For $t>t_0$ the product over $S$ is $t^q$. Cancel this power and then let $t$ decrease to $t_0$ in the remaining finite product. This [limit](WardDefectLimit.lean) permits $t_0=0$ and avoids dividing by any zero singular value. Multiplying by $b^q$ gives the advertised result.

In both cases the witness has cardinality $\min(q,\#\{i:\sigma_i<b\})$, and every chosen value is at most every unchosen value. [Budget](WardDefectBudget.lean) handles ties without a chosen labeling across gauge configurations. For $\Lambda_S=b^{|S|}\prod_{i\notin S}\sigma_i$, the result is
$$ b^{k+d}|W_m|^2\le m^d P\,\Lambda_S .$$
Equivalently the largest $\Lambda_S$ for $|S|\le q$ is the product with the $q$ smallest singular values raised to at least $b$. To see maximality, exchange any larger chosen value for a smaller unchosen one, omit choices larger than $b$, and use spare choices below $b$. This only compares products of nonnegative reals.

## Fixed-degree smoothing

Take the nonnegative $4p$-th root of
$$ T_{p,q}(A,b)=\sum_{|S|\le q}\Lambda_S^{2p}. $$
This is $R_{p,q}(b)$. The sum is over slots, **including** any degeneracies. The term indexed by the witness pays for $\Lambda_S$. The [full expansion](WardDefectRetain.lean) gives
$$
 T_{p,q}(A,b)\le
 \sum_{S}\Lambda_S^{2p}=\det((A^\dagger A)^p+b^{2p}I).
$$
Equality holds for $q\ge N$. [Reference](WardDefectReference.lean) and [Extract](WardDefectExtract.lean) show in particular that $R_{p,0}(b)=|\det A|^{1/2}$ and $R_{p,q}$ is no larger than the full weight at the same $b$. If there are more than $q$ zero singular values all included terms vanish. The total number of retained terms can still grow with $N$. The point of the truncation is the maximal number of slots touched simultaneously.

The [interpolation proof](WardDefectInterpolation.lean) works without continuity of a spectral frame. Set
$$
 f(t)=\prod_i(\sigma_i^{2p}+t b^{2p}).
$$
The desired sum is the sum of its coefficients of degrees $0$ through $q$ inclusive. At the distinct real nodes $t_j=j^{2p}$ for $0\le j\le N$, $f(t_j)$ is the absolute determinant of $(A^\dagger A)^p+(jb)^{2p}I$ where $j$ is the integer node index. Hence each sample is continuous in $A$. [Weights](WardDefectWeights.lean) uses the inverse of the fixed Vandermonde matrix to recover the sum. No inverse of a field-dependent matrix is introduced. This is an exact argument for continuity. The numerical checks use positive convolution to avoid interpolation error.

## Integrating at one mass

[Envelope](WardDefectEnvelope.lean) constructs $Z_{p,q}(b)$ on the actual Haar product. Its integrand $g_\beta R_{p,q}$ is continuous on the full space because the usual continuous kernel extension equals the original kernel wherever $g_\beta\ne0$. At $q=0$ the integral is the original vacuum integral $Z_m$ for the physical regulator.

On an array continuous in the links suppose $d$ is a common lower bound on its border defect on the nonzero-density set. For any fixed $q\ge k+d$ and bound
$$
   \sqrt{m^d P(U)/b^{k+d}}\le L,
$$
[Original](WardDefectOriginal.lean) gives
$$
 \left|\frac{\int g_\beta W_m}{Z_m}\right|\le L\,\frac{Z_{p,q}(b)}{Z_m}
$$
with $Z_m>0$. The numerator theorem also gives integrability. At $m>0$, $Z_m$ is the total in [the original sea law](../mass_gap_u12_original_link_ward_20261229/SeaPartition.lean). The [positive expectation comparison](WardDefectCompareLaw.lean) uses this same total. The right side stays independent of the row array except for the displayed budget and length. A pointwise index discrepancy can vary with the gauge field. A fixed $d>0$ must be justified on the region to which the estimate is applied.
