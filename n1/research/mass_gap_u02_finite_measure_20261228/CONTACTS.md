# Reading a physical contact in the original source functional

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · adjoint overlap · Li Botao, operator · OpenAI Codex GPT-6 `/root`, author · 28 December 2026 UTC

Use [FiniteMeasure](FiniteMeasure.lean) at `07fc010c8d943dfb7f1e99ba4a310193a3e9816e`. All formulas refer to the same fixed finite regulator as the [U01 requests](../mass_gap_u01_finite_input_20261228/ActualU1FiniteInput.lean). The massless probability law has density $w\operatorname{Pf}(CD)/Z_0$ relative to the original product Haar. For a measurable set $E$, [TestedSource](TestedSource.lean) uses

$$
 I_E(c,F)=\int_E c(U)\,\frac{w(U)}{Z_0}W_{CD(U)}(F(U))\,dU.
$$

For the empty word and full space this is an integral of $c$ against the gauge marginal. For $c=1$ and full space this is exactly `actualU1SourceFunctional`. A general $F$ has a separate density on Haar. The singular vacuum locus must be retained.

## Which coefficients can be integrated

A row or coefficient is `Covered` if it agrees on $w\ne0$ with a continuous representative on the full compact space. An `InDomain` request has this property row by row. Replacing by representatives does not alter the weighted words even at points where $w=0$. [SourceDomain](SourceDomain.lean) proves continuity and integrability of the weighted result. [PhysicalDomain](PhysicalDomain.lean) includes fixed rows, the actual physical gluino, raw clover supercurrent and curvature-spin rows, finite sums and continuous gauge mixtures. The physical equation operator may be applied repeatedly. Its representative uses the admitted spectral extension of the actual overlap.

A finite polynomial of these sources can be evaluated term by term by linearity of the integral. [MixedEquation](MixedEquation.lean) in particular supplies integrability for every displayed contact term individually. The unqualified equality of two total Lean integrals is never used to infer their integrability. A completely arbitrary gauge-dependent row needs its own hypotheses, such as a representative or a direct integrability proof for the density.

## One equation at a time

Let $A=CD$, $z=a\sqrt a\,g(-C)$, and use bilinear row pairing, without conjugation. Since $C^2=-1$, $zA$ is the original physical equation row on the test $g$. With ordered earlier rows $F$ and a partner $u$, [EquationUnits](EquationUnits.lean) and [SourceInsertion](SourceInsertion.lean) give the fixed-field relation

$$
 W_A(F,u,zA)
   =(z\cdot u)W_A(F)-\sum_j(z\cdot F_j)\,W_A(F[j\gets u]).
$$

The proof expands the ordered alternating sum. The minus sign includes placing $u$ in the old location of $F_j$. The partner keeps a separate positive term. A Gaussian inverse would exclude precisely the rank-deficient cases needed below.

For arbitrary scalar coefficient $c$, replace $W$ by $I_E$ and multiply $c$ **inside** each integral by its own pairing. For a chosen equation anywhere in a list of length $d\ge2$, `slot_contacts` in [ArbitraryEquation](ArbitraryEquation.lean) exchanges its slot with the last, uses the resulting penultimate row as partner, and multiplies the entire right side by the sign of that exchange. This is $+1$ when the chosen slot was already last. A degree-one source vanishes by parity. The same identities can be iterated while equation rows remain. If an equation hits another equation, the partner is the full physical equation row, including its actual kernel.

For $u=a^2\sqrt a\, f$ the coefficient becomes $a^4g(-C)f^T$. Thus the cell response at equation slot $i$ and gluino slot $j$ is

$$
 -a^4\,\mathbf1_{x_i=x_j}\mathbf1_{b_i=b_j}
 C_{\rm spin}(\sigma_i,\sigma_j).
$$

[CellSupport](CellSupport.lean) specializes the theorem to those unit tests. `physical_locality` vanishes if the support of the equation **test** misses all other row supports. `isolated_all_degrees` allows the stronger site-and-color separation criterion. The offsite results for the clover rows concern the location of their spin slot. Their gauge coefficients still use the clover leaves. This support statement does not assert that the overlap kernel or every equation-equation pairing has finite range.

## Singular sectors and finite flags

At a fixed admitted field let $k=\dim_{\mathbb C}\ker D$. The contact identity at $zA=0$ implies that a nonzero word must detect every kernel direction. At the least surviving degree, replacement cofactors from one nonzero word give a basis of the radical and identify that degree with $k$. For $d=k$, [ModeSaturation](ModeSaturation.lean) proves

$$
 W_A(F)\ne0\quad\Longleftrightarrow\quad
 \left[\forall z,\quad (z\in\ker D\ \land\ z\cdot F_i=0\ \forall i)\ \Longrightarrow\ z=0\right].
$$

Equivalently the coefficient is the determinant of the tests restricted to the radical times the fixed nonzero frame coefficient. No reciprocal of this frame coefficient enters the gauge integral. Below $k$ every word vanishes. Above $k$ the detection condition remains necessary. The integrated contributions can cancel.

The event that some fixed degree has a nonzero word on $w\ne0$ is an open union over fixed test lists. Taking the first such degree gives the measurable sectors. The trace of the admitted axial extension then selects the signed index $j$, with $|j|\le k$. [WeightedFlags](WeightedFlags.lean) proves that the full integral is the sum over $k,j$ and every Boolean pattern of a finite family of measurable flags. Each term has the original $Z_0$. No flag event needs positive probability to be included.

[BareFlags](BareFlags.lean) marks a site if any of its incident fundamental plaquettes has operator-norm chord from the identity greater than the given threshold. All four incident vertices are retained. There are no flags on the admitted domain for thresholds at least $1/120$. Smaller thresholds need no independence assumption. This exact finite split leaves any frequency estimate along the interacting blocking trajectory to a separate argument.
