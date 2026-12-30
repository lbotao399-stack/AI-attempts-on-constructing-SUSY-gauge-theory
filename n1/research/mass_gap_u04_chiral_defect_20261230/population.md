# Low counts at a closed threshold

## An exact Borel observable

Write $x=\sigma_i^2/h^2$ with $h>0$. For $c>0$ let $\phi_c(x,j)=c/(x^j+c)$. As $j$ goes to infinity, both $\phi_1$ and $\phi_2$ tend to one below the threshold and zero above it. At equality they give $1/2$ and $2/3$ respectively. Thus
$$3\phi_2(x,j)-2\phi_1(x,j)\longrightarrow\mathbf1_{x\le1}.$$
The [gate](WardDefectClosed.lean) is a signed combination. It is allowed to exceed one at finite order. For positive integer $j$ each of the two sums over slots is exactly a [continuous trace](../mass_gap_u04_actual_ward_gram_20261230/WardGramMoment.lean) at radius $h c^{1/(2j)}$. [Probes](WardDefectProbes.lean) and [Count](WardDefectCount.lean) therefore give a measurable count of **all** slots below or equal to $h$ on a continuous matrix family. [Threshold](WardDefectThreshold.lean) proves integrability of the powers with lower-count indicators on the original sea. It uses the continuous kernel extension for measurability and the original kernel in the actual expectation.

## Extracting multiplicity before taking roots

Fix a set of $n$ slots with $\sigma_i\le h$ and a degree $\ell\le\min(n,q)$. For each $\ell$-subset $S$ of this set,
$$ \prod_i\sigma_i\le (h/b)^\ell\Lambda_S .$$
Raise to $2p$ and sum over all such $S$. Since $|\mathrm{vacuum}|^2=\prod_i\sigma_i$ on the gauge support, [Subsets](WardDefectSubsets.lean) and [Extract](WardDefectExtract.lean) give
$$
 \binom{n}{\ell}^{1/(4p)}|\mathrm{vacuum}|
 \le (h/b)^{\ell/2}R_{p,q}(b).
$$
The binomial factor comes from **distinct slot subsets in the true expansion**. There is no independence assumption. No division by the vacuum or by a singular value occurs.

For a positive integer moment order $r$ take $q=4pr$. If $n\ge q$, use $\ell=q$ and $\binom nq\ge(n/q)^q$ from [Binomial](WardDefectBinomial.lean). If $d\le n<q$ use $\ell=d$ and $n^r\le q^r$. Hence, for $d\le q$ and $0<h\le b$,
$$
 \mathbb E_m\left[N_h^r\mathbf1_{N_h\ge d}\right]
 \le q^r(h/b)^{d/2}\frac{Z_{p,q}(b)}{Z_m}.
$$
[Moments](WardDefectMoments.lean) gives the pointwise inequality and [Observed](WardDefectObserved.lean) the integrated one. The proof works at any $m>0$.

## The second moment

Choose $q=8p$, $r=2$. For $4\le n<q$ take $\ell=n$. For $n\ge q$ use the large-count bound above without lowering the exponent $q/2$. For $y=h/b\le1/4$, both cases use
$$
 j^2 y^{j/2}\le 16 y^2,\qquad j\ge4 .
$$
The ratio of consecutive terms is at most $(5/4)^2/2<1$. This [tail bound](WardDefectTail.lean) makes the constant independent of $p$. [Rare](WardDefectRare.lean) proves the pointwise inequality
$$
 n^2\mathbf1_{n\ge4}|\mathrm{vacuum}|
 \le16(h/b)^2 R_{p,8p}(b).
$$
Any subset of the low slots may be used.

There are two sharpness checks **for this algebraic comparison over unrestricted finite spectra**. They are independent of whether a family of spectra is realized by a physical gauge field.

* Four singular values all equal to $h$ give $R_{p,8p}/|\mathrm{vacuum}|=(1+(b/h)^{2p})^{1/p}$. At $h/b\downarrow0$ the coefficient $16$ is necessary.
* With all $n$ singular values equal to $h=b/4$ the ratio becomes
  $$\left(\sum_{j\le q}\binom{n}{j}4^{2pj}\right)^{1/(4p)}=O_{p,q}(n^{q/(4p)}).$$
  Thus no fixed $q<8p$ suffices with a dimension-independent constant for all $n$. The [exact checker](check_truncation.py) includes finite witnesses.

## Passing to the overlap index

Applying [the chiral inequality](WardDefectSelection.lean) to the empty word gives $|\nu|\le\dim\ker A_0$. By the normal matrix identity,
$$
 A_m^\dagger A_m-m^2 I=(1-m^2)A_0^\dagger A_0.
$$
[Multiplicity](WardDefectMultiplicity.lean) and [Bottom](WardDefectBottom.lean) give $|\nu|\le\#\{i:\sigma_i=m\}$, including $m=1$. Thus the same inequality with $h=m$ controls the large-index square at degree $8p$ by [Restricted](WardDefectRestricted.lean). On the original positive probability, [Variance](WardDefectVariance.lean) proves the exact decomposition into this large-index square and four times the indicator of $|\nu|=2$. The only index hypothesis here is the already proved [evenness](../mass_gap_u02_finite_measure_20261228/OverlapIndex.lean).
