# Further ultraviolet and positivity estimates

**23 November 2026.** These are reviewed research lemmas toward four-dimensional pure $\mathcal N=1$, $SU(2)$ supersymmetric Yang–Mills. The continuum existence theorem remains open. This directory is based on main commit 9ffa4f4d5d24ccd74b98c0a4a1f2d5d1b93de62b.

## 1. A local bound for the native fine-gluino determinant

[Full proof](fermion_fifth_remainder.md) · [Exact certificate](fermion_fifth_remainder.py)

The existing native operator is $L=\not D+2B^\dagger B$. The new result gives an explicit fifth singular-value bound for its inverse, uniformly over the admissible backgrounds and torus periods. It also gives a local version with no volume factor. The perturbation includes the actual change of the covariant average: for the connection difference $a$,

$$
\|L(A+a)-L(A)\|\le17\|a\|_\infty.
$$

Writing $T=L^{-1}[L(A+a)-L(A)]$, the degree-at-least-five relative Majorana determinant series is absolutely convergent when $\|T\|<1$:

$$
\mathcal R_5(T)=\frac12\sum_{r=5}^{\infty}
\frac{(-1)^{r+1}}r\operatorname{Tr}T^r,\qquad
|\mathcal R_5(T)|\le\frac{\|T\|_5^5}{10(1-\|T\|)}.
$$

Here $\|T\|_5^5$ is the sum of fifth powers of its singular values. The note derives exponentially decaying cyclic response bounds and an absolutely convergent sum of perturbation loop activities containing a specified lattice site, with a bound independent of volume. At physical block size $\ell$, the total bound carries the exact factor $\operatorname{Vol}\,\ell$. Its sum over successively three times finer scales converges for bounded physical perturbations.

The four lower operator degrees have not been replaced by local counterterms. The massless coarse Pfaffian remains present, including its zero modes and source minors. The perturbation loop activities depend on the entire fixed background; no closed joint gauge-and-fermion renormalization induction is claimed.

## 2. Strict normalization for the Wilson Majorana regulator

[Full proof](dyadic_majorana_normalization.md) · [Exact certificate](verify_dyadic_majorana_normalization.py) · [Independent replay](audit_majorana.py) · [Review](normalization_review.md)

For one adjoint Majorana field, periodic space, and open time with a power of two time slices, strict normalization and normalized joint link-reflection positivity now hold for

$$
0\le\kappa\le\frac16.
$$

This extends the earlier sufficient range $0\le\kappa\le1/8$. The proof uses a doubling inequality obtained by retaining the trivial character and the empty crossing-fermion term after expressing the integral as a sum of reflected squares. The endpoint has a separate open-set argument using two noncommuting spatial holonomies.

The exact certificate includes a negative individual-background Pfaffian at $\kappa=83/500$. The larger interval therefore concerns the positive integrated partition function. It does not assert pointwise Pfaffian positivity.

This is the Wilson fermion regulator from the [previous reflection proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7dd2f9a1126e1532cb0ecde08b77e271f8076fa1/n1/research/continuum_20261123/wilson_majorana_reflection.md). It is distinct from the native blocked gluino in Section 1. These two results have not been combined into one regulator with every required property.

## 3. Relation to the released pure Yang–Mills construction

[Source map](yang_mills_source_map.md)

The source map identifies the exact nonlinear blocking interface that needs a gauge-and-Majorana extension, and distinguishes the coupling trajectory from convergence of renormalized correlations. The released bosonic construction has a full cutoff limit at fixed volume, followed by a subsequence in volume. Its assessment does not claim a mass gap or uniqueness of the infinite-volume limit. The source map is a reading audit, not an independent build of the complete Lean development.

The current main branch also contains the [exactly massless partition bound](../../massless_partition_bound.md). That controls the normalization and dimensionless gauge energy per cell. The new determinant bounds here address local higher-degree fine-fermion terms. Neither result supplies the missing comparison of all renormalized correlations across physical gauge spacings.

## Verification

From the repository root:

~~~sh
python n1/research/ultraviolet_20261123/verify.py
~~~

The three scripts use exact rational and symbolic arithmetic. The independent replay uses a separate Pfaffian elimination order. The finite certificates check constants and algebra; the all-volume analytic statements are proved in the notes. See [verification output](verification.txt), [review](fermion_review.md), and [manifest](manifest.json).
