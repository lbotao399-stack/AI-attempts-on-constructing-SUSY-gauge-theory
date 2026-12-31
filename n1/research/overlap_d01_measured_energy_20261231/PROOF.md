# Proof with the original contact and divisor

[Statement and notation](README.md) · [Source estimates](SOURCES.md)

## 1. Variation of the centered coefficient

On a single draw put $H=\sum_i d_t\|f_iK_t\|^2$, $D'=aD_*$, and

$$
 S=\tfrac12(d_tD'+H),\qquad
 V=(d_t-d_0)D'/\eta+\eta H,\qquad
 \Delta=1-Z_0/Z_t .
$$

The [partition estimate](../overlap_d01_retained_pairs_20261231/PROOF.md) applies to arbitrary rows once their energy is supplied. The proof of (2) uses chirality. The deterministic step works for all rows. On each height put $S_c$ equal to its part of $S$ using $\|E_c k_c^*\|^2$ and the full family energy projected onto $E_c$. The [split bound](../overlap_d01_retained_pairs_20261231/SeaChiral/Envelope.lean) with parameter one gives $\sup_{[0,t]}|A_c|\le S_c$ and $\sum_c S_c\le S$. The path bound uses parameter $\eta$, giving $\sum_c\ell_c(A_c)\le V$. These bounds allow repeated eigenvalues, a kernel and partitions beginning at zero. The price for replacing $A_c$ by $\widehat A_c$ is at most $\Delta S_c$ by monotonicity of the factor $Z_0/Z_m$. See [Envelope](SeaMeasured/Envelope.lean).

By (2), $\int S\le aPZ_t$ and $\int H\le aPZ_t$. Since $Z_t-Z_0\le2K\eta^2 Z_0$, the integral of $V+\Delta S$ divided by $Z_0$ is bounded by
$$
 aP\{2K\eta+\eta(1+2K\eta^2)+2K\eta^2\}.
$$
This is within the stated allowance $(2+10K)aP\eta$ of the more general [simultaneous](SeaMeasured/Maximum.lean) inequality. Taking pointwise suprema in the extended nonnegative reals preserves these bounds.

## 2. Identify the original word through the kernel

The unit-mass contraction is $C_c$ by the charge conjugation convention and self-adjointness of the height projection. At positive mass, split the uncentered inverse into the unit term and $(1-m)K_m$. The two-letter field word places a minus sign on the contraction. In [Unscaled](SeaMeasured/Unscaled.lean) this gives $(1-m)A_c-d_m C_c$. When $g=0$ both sides vanish. The left side is the original Berezin polynomial times $g$, and the centered coefficient and $d_m$ on the right are continuous down to zero by their undivided definitions. The identity at zero follows along the same positive sequence for all three quantities, as checked in [ThroughZero](SeaMeasured/ThroughZero.lean). Substituting a pseudoinverse at a singular field would require a different argument.

By Cauchy and Parseval,
$$
 \sum_c |C_c|
 \le \tfrac12\sum_c\Big(\sum_i\|E_cf_i^*\|^2+\|E_c k_c^*\|^2\Big)
 \le \tfrac12\Big(\sum_i\|f_i\|^2+D'\Big)\le aP .
$$
In particular the bound has no factor counting the heights. See [Contacts](SeaMeasured/Contacts.lean).

## 3. Account for both kinds of variation

Multiplication by $1-m$ adds at most $t S_c$ to the length. The coefficient $b_c d_m C_c$ adds at most $(d_t-d_0)|C_c|$. For the tuned path use
$\sup|B_c|\le S_c+d_t|C_c|$ and pay once for the decrease of $Z_0/Z_m$. Thus the larger of the two lengths is at most
$$
 \ell_c(A_c)+(t+\Delta)S_c+
       (d_t-d_0+\Delta d_t)|C_c|.
$$
This argument precedes summation over heights. The same majorant works simultaneously for all lists and both normalizations, even when the worse one depends on the draw and height. See [Restore](SeaMeasured/Restore.lean), [Total](SeaMeasured/Total.lean) and [Choice](SeaMeasured/Choice.lean).

The last scalar has integral **exactly** $2(Z_t-Z_0)$ because the link marginal is the original Haar marginal. The additional integrated cost in units of $Z_0$ is consequently bounded by
$$
 aP\{t(1+2K\eta^2)+4K\eta^2\}\le aP\eta(1+6K).
$$
Together with §1 this proves [actual](SeaMeasured/Result.lean). All estimates were on common majorants. No exchange of a supremum with a path integral or an auxiliary conditional expectation is used.

## 4. A sharper consequence for a common right row

For a fixed right row of squared norm $\le aD_*$ and a fixed unit combination of the left family, sum over a common set of heights. On any two nodes $m,m'$ of the interval the difference of the two normalized field-word integrals is bounded by $(3+16K)aP\eta$. Indeed integrate the two-node estimate with the same choices at both nodes. More generally each increment may be paired with its own bounded test, provided the underlying word and its height choices stay fixed along the list. This concerns the variation of the word tested against these functions. It gives no control over the variation of a changing test itself.
