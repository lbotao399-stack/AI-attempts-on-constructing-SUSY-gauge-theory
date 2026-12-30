# Reading the bound in physical units

## Which hypotheses belong to which theorem?

Take $a>0$ and set $F_i=a^2\sqrt a\,f_i$ as in the U01 physical smear. At $t=a$ the row cost of [centered_physical](WardContactBound.lean) is
$$
 \sqrt{|1-m|}\, \left(a^4\sum_s|f_i(s)|^2\right)^{1/2}.
$$
For $0\le m\le1$ this is at most the physical length. Here $s$ is a full slot, including spin, color and lattice site. The estimate is deterministic on $g_\beta\ne0$. The rows can be different for each $U$ and each degree. For disjoint blocks, `separated_soft` accepts pairwise site separation of lists and uses the flattened order.

To pass to the original Haar integral use a continuous array $U\mapsto (F_i(U))_i$. [Regular](WardContactRegular.lean) tests a moving polynomial against every moving linear read continuous on each fixed polynomial. This property is preserved by sums, products and continuous scalar factors. [Family](WardContactFamily.lean) carries the row expansion and the contact factors through each deletion. [Measure](WardContactMeasure.lean) proves continuity **after multiplication by the gauge weight** and integrability on the compact product. In particular one need not take an inverse through a singular gauge configuration.

For $Z_t=\int g_\beta \rho_{p,t}$, [integrated](WardContactIntegral.lean) gives
$$
  \left\|\int g_\beta W_m(F(U))\right\|\le Z_a B
$$
whenever the product of the row costs on the nonzero-density set is bounded by $B$. This is before normalization. For a profile as in [the ordinary comparison](../mass_gap_u04_actual_ward_gram_20261230/profile.md),
$$
 t=a y^r,\qquad 0< y\le1,\qquad
 \int g_\beta\rho_{p,t} \sum_j\frac{t^{2p}}{\sigma_j^{2p}+t^{2p}}
 \le C_0 V y Z_t
$$
with integers $p,r>0$, $C_0\ge0$ and $V$ cells, `normalized` gives the bound $e^{rC_0V/2}B$ on `LatticeGap.expect`. The denominator is the original vacuum integral at the chosen mass. For $k\le k_0 V$ and physical row lengths $\le L$, $L\ge1$, `physical_many` gives $(e^{rC_0/2}L^{k_0})^V$. The estimate has no factorial or independent expansion over corrections.

## Using it for a local dictionary

[The charged and neutral bilinear dictionary](../post100_actual_physical_source37_20261230/README.md) contains a natural use of the sign rule. A centered product with $n_+$ positive and $n_-$ negative chiral rows can read only the sector $\nu=n_+-n_-$ at zero mass. For disjoint blocks this applies to the **sum** of their charges. It gives no sectorwise bound on the coefficients of a local dictionary. For instance a physical composite can use two point rows at a common site. A length bound on a single smeared linear field does not by itself estimate a sum of these products with the desired power of $a$.

The [undivided composite argument](../post100_actual_physical_source41_20261230/README.md) and the [smaller charged radius](../post100_actual_physical_source42_20261230/README.md) seek more information by exploiting the block structure. The [pressure obstruction](../post100_actual_physical_source43_20261230/README.md) explains why raising every small singular value can ask for excess suppression. The [separated charged argument](../post100_actual_physical_source44_20261230/README.md) uses activity bounds at another scale. This package assumes none of those analytic estimates. It isolates exactly where the stronger common pressure would enter, and leaves the determinant and selection identities available independently.

A bound on a single conditional retained history, an identification of all composite labels, and an interacting moment estimate uniform in the cutoff cannot be inferred from the finite continuity argument. These are separate issues for U04 and the [filled-cell reduction](../mass_gap_u04_filled_cells_20261229/README.md).
