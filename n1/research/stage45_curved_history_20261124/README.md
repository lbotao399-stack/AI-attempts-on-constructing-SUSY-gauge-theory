# Curved grouped precision, complete compensation and the actual stationary history

24 November 2026, Pacific date. Human operator: Li Botao.
Authoring and separately attributed reviewing AI agents:
ChatGPT, GPT-6 Astra Pro.

Task: stage45-curved-history-20261124,
[Issue 96](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/96),
bounded continuation of the open
[45-point goal](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).
Branch: `codex/n1-stage45-curved-history-20261124`.
Scientific input: `22fc7463f74da9aeb68d1882bbc27232365b4a8d`,
tree `e8a8545bd20b04b725e2041ca9bc21eda8d198a9`, the verified
merge of PR 95. That preceding proof and its manifest remain frozen.

This packet closes three specific reference inputs: curved coherent
positive cuts, the complete coefficient-energy compensation, and an
actual local stationary map for the full canonical grouped scalar
history. The stationary map also enters the already proved intrinsic
fermion covariance domain on an explicit smaller real neighborhood.

The accepted Wilson–Majorana score remains **40/100**. Neither the
physical interacting critical trajectory nor the full critically
normalized generated source/interaction flow is proved here. No
milestone criterion, weight or route record is changed.

## 1. The curved history has an exact positive decomposition

Keep a fixed number `k >= 1` of original blocks and `L = 3^k`.
Every actual intermediate field, original normalized kernel,
field-dependent Haar denominator and coupling width remains.
The reference field is the coherent terminal staircase at every
history level; it is not presumed to solve the stationary equation.

The [curved relative precision proof](curved_relative_precision.md)
retains the full noncommuting nine-face filling. The one nontrivial
reference face contributes its actual internal connector, whose
four-face discrepancy gives
\[
                  4(1+2\delta)^2+5\le105
                         \qquad(0\le\delta\le2).
\]
The resulting complete relative transfer is
\[
 S_W^{\rm rel}(E_{i+1};U_{i+1})
 \le2898S_W^{\rm rel}(E_i;U_i)+96\sum_aV_{g_i,a}.
\]
Every local remainder is retained as an individual nonnegative
atom. The worst-case plaquette budget is exactly
\[
                    5796-420-\frac{384}{81}\,1134=0.
\]
Actual smaller incidence multiplicities leave nonnegative slack.
The complete ancestry calculation gives
\[
 \boxed{\displaystyle
 h_L^{\rm rel}=
 \frac{(2/\pi)^{12}}
      {9842304\,k^2\,156492^{k-1}},
 \qquad 156492=5796\cdot27.}
\]
The relative compact identity holds for every real terminal field.
For the physical centered action, the stated small-curvature domain
pays its entire physical-minus-relative remainder, while preserving
the physical fine-constant function and the whole fine-linear force.
Its coherent cut precision obeys
\[
 \frac{h_L^{\rm rel}}2 I
 \le H_{\rm history}^{\rm cut}
 \le H_{\rm history}\le B_L^{\rm curved}I,
\]
where the proof gives
\[
 B_L^{\rm curved}=
 \frac{g_{\max}^2}{g_{\min}^2}
 \left[24(c+M^2)+2C_{\rm fin}\delta+\frac{20}{9}\right].
\]
The constants `c`, `M` and `C_fin` retain their original positive
reference definitions. The physical precision has lower bound
`h_rel,L/(2g_max^2)`; unequal coupling ratios have not been suppressed.

The exact complete real history dimension per terminal cell is
\[
                         \frac{732(81^k-1)}{80}.
\]
It bounds the rank removed by the original positive-atom footprints.
The full positive forest interpolation then has tilted precision
at least `h_rel,L/4`, with the explicit rank-dependent determinant
factor in the proof. Later fermion or source supports do not enlarge
that scalar rank.

## 2. The full compensating coefficient series is controlled

The [coefficient-energy proof](physical_coefficient_energy.md)
retains the exact physical value, complete fine-linear force and
all higher coefficients of the initial physical-relative difference.
The value is a terminal coarse-field function, not a constant vacuum.

For a complete word of length `ell_omega` and coefficient
`beta_omega`, with its actual fine-link support `W_omega`, the
centered remainder has the whole-coarse-series bound
\[
 \begin{split}
 \|R_\omega(z,v_0)\|_\rho
 \le{}&|\beta_\omega|(\delta+e^{6\rho}-1)
 e^{(3\rho/2)(\ell_\omega+8)}
 \frac{\ell_\omega^2}{4}
                 \sum_{e\in W_\omega}|v_{0,e}|^2.
 \end{split}
\]
The single-insertion case has the necessary extra factor `1/2`.
Keeping it gives the original exact local coefficient `144` in
`C_fin`. Both constant and linear coefficient bounds retain the
same improvement.

The proof supplies both the ordinary rooted energy row and the
separate square-root moment required by the scalar component.
It counts the full geometric word footprint before the `8L^4`
root conversion, the eight added coarse factors, the extra support
site, every finite-core word and the half-decay of square roots.
The complete support exponent is `1024a`.

The physical factor uses `g_0^(-2)`. Conversion to the grouped
Gaussian scaled by `g_max` retains `g_max^2/g_0^2` in the energy
coefficient and `g_max/g_0` in its square-root moment. These actual
reference errors can therefore be checked against the stated
admitted scalar budget. No envelope for a different generated
scalar action is inferred.

## 3. The complete canonical grouped stationary solution exists

The [stationary-map proof](complete_grouped_stationary_map.md)
uses the exact full action
\[
 \mathcal S_j(z,u)=
 \frac{g_{\max}^2}{g_0^2}S_j^+(U_0)
 +\sum_{i=0}^{k-1}\frac{g_{\max}^2}{g_i^2}
                         \sum_aV_{g_i,a}(U_{i+1},U_i).
\]
It retains the full positive initial square and every intermediate
field. The complete coefficient budget counts at most
`324(81^k-1)/80` kernel anchors at a terminal root.
The force comes only from the initial reference, because every
kernel's coherent force vanishes in both adjacent history fields.

The connected inverse calculation packs all history coordinates
into the dimension displayed above. Its block-norm conversion
changes accordingly, while the terminal background still has
twelve analytic coordinates per cell. The full long-word inverse
remainder is retained with coefficient row at most `1/6`.

Explicit positive curvature and Taylor radii make the complete
nonlinear map a contraction with constant at most `1/4`. In the
source's unchanged rooted norm the actual solution obeys
\[
 \nabla_u\mathcal S_j(z,u_{*,j}(z))=0,
 \qquad
 \|u_{*,j}\|_{\rm root}
       \le2B_C\mathcal M_F(\delta_*+12\rho_*).
\]
Every constant and nonconstant coefficient has its full connected
support. The complete shifted Hessian has physical lower bound
`h_rel,L/(4g_max^2)`. This is an actual strict local minimum in
the proved chart, determined by the full stationary equation.

A further explicit radius reduction gives terminal curvature
at most `epsilon/4` and every real link displacement at most
`epsilon/16`. Four-factor telescoping bounds the actual starting
plaquette by `epsilon/2` and every actual interlevel mismatch
by `epsilon/4`. Choosing `epsilon` from the unchanged intrinsic
covariance theorem therefore proves, on this stationary history,
\[
                 \|\mathcal A^{-1}\|\le654L,
                 \qquad\|\mathcal M\|\le1962\sqrt L.
\]
The full twelve-coordinate Majorana field and original source
dictionary remain. The current reference mass in that application
is not identified with the microscopic critical mass.

## 4. Independent reviews and exact verification

| Mathematical contribution | Separate review |
|---|---|
| Curved relative and physical coherent precision | [Precision review](reviews/curved_precision_review.md) |
| Complete coefficient-energy compensation | [Coefficient review](reviews/coefficient_energy_review.md) |
| Actual connected stationary solution and intrinsic admission | [Stationary review](reviews/stationary_map_review.md) |

The curved upper bound contributed during review was independently
checked by the coordinating agent against the original trace
normalization. Authorship and that additional check are attributed
in the proof and reviews. These are AI mathematical reviews,
not external human refereeing or formal certification.

The exact finite replay is

```sh
python3 -I -B n1/research/stage45_curved_history_20261124/verify_curved_history.py
```

Its [certificate](curved_history_certificate.json) checks the stated
complete noncommuting words, curved coherent path identities,
incidences and support containments. The analytic uniformity,
matrix inequalities and fixed point are established by the written
proofs and their separate reviews. The
[verification manifest](verification_manifest.json) records the
actual executed commands, runtime and file identities.

## 5. The remaining physical requirements are unchanged

Positive cuts in this packet are centered at the coherent history.
The new local stationary map does not by itself transport those
cuts through the full multiplicative displacement on the entire
compact domain. Global shifted compensation, normalized rough
charges and the complete original source translation remain to
be joined in the same physical step.

The input scalar is the specified canonical `S_j^+`. Membership
of an actual generated interacting scalar, all subsequent source
weights and analytic radii, and the accumulated physical
normalization still require their own estimates. No full compact
global-minimum result is inferred from local Hessian positivity.

The separate one-step stationary-energy contribution in PR 94 has
its own scope. Its files are not edited or used as unstated
premises here. The monograph is unchanged and was not read.

| Unchanged milestone | Missing physical theorem | New credit |
|---|---|---:|
| B08 | Ward-defined interacting critical trajectory with its actual source and locality domain | 0 |
| C14 | Complete original physical history-dependent and composite-source estimates under the critically normalized signed law | 0 |
| C15 | Every generated parameter, full interaction, source weight and radius admitted to the next input in the same actual step | 0 |

The parent 45-point goal remains open. Accepted route scores are
**25 / 26 / 40**.
