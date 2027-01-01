# Retained chiral pairs along a mass interval reaching zero

[Mass variation](SeaChiral/Result.lean) · [Low window](SeaChiral/Narrow.lean) · [Replacement error](SeaChiral/Small.lean) · [Proof](PROOF.md) · [Physical inputs](SOURCES.md) · [Verification](REPLAY.md)

For **two ordinary centered slots and no further exterior slots**, one integrated diagonal reading per chiral input row controls arbitrary sharp height tests on the full history. The first row can come from the actual gauge-dependent retained map. The second row needs only a counting norm bound for the variation estimate. Both rows may come from the recorded family for the sharper low-window estimate.

The parameter that varies here is the bare sea mass. A single upper cutoff $t$ is sufficient. There is no lower bound on a mass node, no inverse smallest positive height and no cost per partition point. The original positive-mass trajectory and its general fixed-degree conclusions in [Start](../mass_gap_d01_vanishing_sea_mass_20261229/start.md) are unchanged.

## Statement

Fix a regulator and the original probability space of histories before multiplying by the gauge density $g$ and the Pfaffian $p_m$. The link marginal is product Haar. Write $Z_m=\int g p_m\,d\mu$, $0<t\le1$, and $a$ for the mesh. Use the **original** height projectors $E_c$. At positive mass write $K_m=(1-D)D_m^{-1}$. In the orientation of [the native slice](../overlap_d01_all_record_pairs_20261231/SeaLocal/Piece.lean) use

$$
 A_c(m)=-g p_m f_c E_c K_m k_c^*,\qquad
 \widehat A_c(m)= (Z_0/Z_m) A_c(m).
$$

The right source is the charge partner of $k_c$. Interchanging the two slots changes the common sign. At zero take the undivided polynomial. For $f_c$ choose any linear combination of a fixed finite recorded family $f_i$ with coefficient vector of norm at most one. Let $\sum_c\|E_c k_c^*\|^2\le aD_*$, so a single right row of squared norm at most $aD_*$ is allowed. The choices can depend on the whole draw and on $c$ and stay fixed along the path at that height. Each height can have its own finite ordered partition in $[0,t]$. Define $V$ and $\widehat V$ by summing the lengths of the corresponding polygonal paths over $c$.

Suppose [Inputs](SeaChiral/Records.lean) holds with signed budgets $M_i$, $S=\sum_i M_i$. Its consequence used below is

$$
 a\int g p_t\sum_i\|f_iK_t\|^2\,d\mu\le 2 S Z_t.
$$

Assume $D_*,S\le P$, $K,\tau\ge0$, $Z_t/Z_0\le 1+K(e^{-2\tau}+w)$ and $w\le e^{-2\tau}$. Then a **single integrable majorant** covers the supremum of $\max(V,\widehat V)$ over all those choices. Its integral divided by $Z_0$ is at most

$$
                   (2+10K)P e^{-\tau}.                              \tag{1}
$$

[Maximum](SeaChiral/Maximum.lean) puts the supremum inside the domination, avoiding any assumption on the measurability of an optimizing choice. In [Result](SeaChiral/Result.lean) the bound is rapid as $\tau\to\infty$ when the prefactor is polynomial. This is variation of the actual atoms. A test depending on mass can itself have arbitrary variation. An arbitrary fixed mask of modulus at most one costs nothing, and tests of individual increments may be chosen independently.

Two other bounds hold on the same inputs.

* Pick one mass per height. The sum of absolute values has an integrable majorant of integral at most $(D_*/2+S)Z_t$. If $S\le\delta^2 P$ for $\delta>0$, the cost falls to $(D_*/2+P)\delta Z_t$.
* For $c^2\le d^2<1$, choose **both** rows independently from the recorded family with unit coefficient budgets. There is no counting bound required in this assertion. A common majorant for the sum of absolute values, half the raw variation and one third of the varying-divisor variation has integral at most
$$
               \frac{2S Z_t}{a}\sqrt{t^2+\frac{d^2}{1-d^2}} .       \tag{2}
$$
  This holds for arbitrary subcollections of the window and includes the entire kernel at $d=0$.

## Use on a fixed plateau

The [source argument](SOURCES.md) works at $t=a^2 e^{-\sqrt{x_N}}$ and below, with $\tau=\sqrt{x_N}$. The two scales in that argument play different roles. The much larger analytic radius is used only after removing the common scalar. Under the cited interacting estimates we obtain polynomial $S$ for the physical retained rows $B$, and rapidly small $S$ for the discrepancy $B-T$. In particular both the full-height two-slot replacement error at zero and the variation down to zero are rapid. For $d=a b_N$ with $b_N$ rapidly small the low-window estimate is rapid too. Equation (2) alone gives no uniform-in-$N$ smallness for fixed positive $b_N$ and a growing polynomial $S$.

The Lean proofs cover the finite algebra, integration, normalization, partitions, and rapid implication from the stated inputs. The interacting estimates, index condition, identification of the actual history and passage from the source expansions to those inputs are analytic. We make no claim for a general extra occupied line, products of singular Wick factors at zero, an arbitrary physical volume limit, or the full [sharp comparison hold](../overlap_adjoint_20261205/SharpResonance/ROOT_SCOPE_HOLD.md).

## Provenance

Adjoint overlap [D01.2](../../milestones/catalog.md#d012), task `overlap-adjoint-20261205`, [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). This work extends [the row comparison](../overlap_d01_isotropic_rows_20261231/README.md) at [e2ec560a0](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e2ec560a03488b6fcd1f1206ad605edaace7a2f7) on [#2169](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2169). Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for the mathematics, formalization and verification. No score change is requested.
