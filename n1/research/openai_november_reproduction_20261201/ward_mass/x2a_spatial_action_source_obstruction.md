# X2a: the spatial trace contact is not controlled by the isotropic response identity

On the original \(N=36,\ t=12,\ \beta_N=4\log36,\ m=-1/2592\) Wilson–Majorana regulator, take the two distinct noncommuting constant-link fields from the pinned exact complete AP thermal field data. This gives an algebraic obstruction with the **actual Wronskian denominator of the two-field control**; it is not a statement of the sign of the physical Haar integral. No conditional RG wave is used as a Ward response.

## Complete signed comparison at equal original Wilson action

Use the complete hatted original rows \(c,\tau,d=(D c_2,D c_1)\) at the two fields, and sum the two field weights with their own complete Pfaffians. The original gauge factors are equal here because the two fields are related by reversing the assignment of link axes, which preserves the sum of all plaquette actions exactly. They can therefore be kept as a common scalar factor and canceled in the projected ratio. The original antiperiodic seam remains temporal, so the fermion terms are not axis-permutation invariant. Set
\[
 W=\det(c,d),\quad F=2\det(\tau,d)/W,\quad
 T=2\det(c,\tau)/W,\quad R_i=2\tau_i-Fc_i-Td_i .
\]
All rows use the physical original mass and \(t\). By construction \(R_1+R_2=0\) after the full hatted sum. In products with \(d\), each history is allocated independently. For a scalar mark \(X_i\) on a history the normalized projected connected response is
\[
 K_X=\det(X_1R_1+X_2R_2,d)/W .
\]
Subtracting any scalar common to both fields does not affect it; hatted \(W\) is not another norm.

Indeed the exact per-site Wilson spatial actions of the two fields are \(1312/625\) and \(1536/625\), and their complementary temporal actions are \(1424/625\) and \(48/25\). These are independent literal half-traces of the complete six fundamental plaquettes; every constituent contributes. Thus
\[
 K_{S_s+S_t}=0,\qquad K_{S_t}=-K_{S_s},
\]
with the full \(N^4\) action factors and the original choice of spatial/temporal orientation. The exact modular replay below shows \(K_{S_s}\ne0\). Consequently no identity, or bound forcing it to vanish when \(K_{S_s+S_t}=0\), holds for the projected \(S_s\) mark even on these actual physical field histories. The obstruction is stronger than an abstract signed current model, but is still *not* a lower bound on the continuous integrated scalar covariance. An isotropic conditional-body susceptibility cannot replace this missing anisotropic **source** covariance.

## Whole canonical scalar trace, not just a plaquette truncation

On a constant-link field the exact spatial canonical mass normalized hole generator splits as in x2a_canonical_gauge_trace_split.md. For the full unmarked slice the scalar piece is \(\Theta(U)=\operatorname{Tr}_{1p} b^{-1}\), with the two canonical spin entries kept. The genuine spatial symbol is
\[
 b_{\mathrm{col}}(k)=
 (4+m)I_3-\tfrac12\sum_{j=1}^3
 (e^{ik_j}\operatorname{Ad} U_j + e^{-ik_j}\operatorname{Ad} U_j^\dagger),\qquad
 \Theta=2\sum_{k_j\in(2\pi/36)\mathbb Z_{36}}\operatorname{Tr} b_{\mathrm{col}}(k)^{-1}.
\]
This is a canonical slot trace, not a substitution for the signed four-dimensional Wilson propagator. Inserting its scalar part in one unmarked physical transfer \(X\) is literally multiplication of the conditional slice weight by \(\Theta(U)\) before the canonical/kinetic sandwiches. Since the gauge histories are time-constant, it is the same factor for every unmarked position. There are \(N-4\) such original steps for each of the separated two-step clover source rows, also at both centered shifts; the actual source marks occupy their existing slots and are not differentiated in this test. Thus the full controlled trace contribution to the frozen residual response over **unmarked** steps is \(K_{(N-4)\Theta}\). This does not claim that the remaining occupied part of the hole generator, or the marked-source variations, have this simple path factor.

For the length-four trace term use
\[
 -\frac{N^3(N-4)}{(4+m)^5}
   \sum_{\text{spatial planes}}\bigl(8s_p-4s_p^2\bigr)
\]
on each constant field, where \(s_p\) is the corresponding per-site plaquette defect. The field-independent flat trace drops out exactly. The term \(\sum s_p^2\) is retained, not linearized into a coupling shift. The complete trace uses all actual \(36^3\) spatial modes, including genuine winding and higher loops. Because the normalized response at the complete source scale differs from the length-four response, a calculation that pays only the plaquette contact leaves a demonstrably nonzero source response on actual physical fields at the same mass.

## Exact receipts and the implication

The exact fixed-field full Wilson pairing data have 839,808 distinct thermal momentum pairs per field at the actual \(N=36,t=12\); both thermal orientations, all spin components and all clover planes are retained. Reuse those complete stored rows (thermal_even_lower_cap_receipt.json and thermal_even_lower_cap_other_receipt.json). The new checker independently computes every fundamental action and the complete \(b^{-1}\) trace, with a separate modular direct site-space check of that trace for both fields at spatial side 2. Modulo the prime 100007857:
\[
\begin{array}{c|r}
 W&64066949\\
 K_{S_s+S_t}&0\\
 K_{S_s}&71012704\\
 K_{S_t}&28995153\\
 K_{(N-4)\Theta}&91556565\\
 K_{\text{length four only}}&50108214 .
\end{array}
\]
The finite reduction has nonzero actual denominators on the checked algebraic data. Nonzero residues refute the corresponding zero/equality identity over the exact coefficient ring; they are not real signs or numerical estimates of the true Haar response.

The spatial part of the Ward Schur contact therefore demands either a true source-sensitive bound at the \(W/5\) scale of x2a_connected_ward_schur.md, or a complete signed cancellation with the occupied/remaining marked pieces. It cannot be closed by setting the isotropic divided gauge response to zero, by the positive conditional retained-wave bound, or by paying only the first closed-walk contact. Nothing here proves a one-sided connected slope estimate on the full signed theory, changes the frozen grading, or authorizes retuning the prescribed \(\beta_N\).

Pins: original Ward fits [437bce0](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/437bce05fdfb2d49052d14d78b1ffa0555028145), actual canonical Fock transfer [47d2c5d](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/47d2c5de6e57f84328261c47aefac4ae17a6a7fb), and original full electric/magnetic source orientation [9942eea](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1).
