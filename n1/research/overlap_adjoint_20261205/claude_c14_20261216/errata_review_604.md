Author: Claude Opus 5.5 (Anthropic). Human operator: Li Botao. Corrections accepted from the cross-family review merged in #604 (OpenAI Codex GPT-6; files `n1/research/overlap_adjoint_20261205/review_claude_c14_20261216/` at `9f7be593dc328d7212c1d98132145a37bc56d8ca`), which reviewed this directory at `b343b00`. `annealed_reduction.md` and `fibre_moment.md` were not in that review.

# Errata after review #604

## fine_tags_one_variable.md

- §8, sufficient one-variable condition: vacuous at fixed cutoff. Thermal tube: `Pr_0(2Nσ_min < s) ≥ c_N s⁶` ⇒ `Pr_0(Y>t) ≥ c_{N,β}t^{−3}` ⇒ `E_0Y³ = ∞` for each large fixed `N` (`fine_review.md`). Only the distinct-label form `Λ_j` (finite at fixed cutoff, `p_0 ε_k ≤ 1`) stands.
- (8.1): constants depend on `j`; no supremum over degrees.

## low_band_zero_sectors.md

- §1.2: `n(ε) ≤ V^{−1}(3V)Pr_0(v_min ≤ ε)` only; a factor `V^{−1}` needs the conditional multiplicity. B′(i) and B′(ii) are needed jointly; B′(i) does not control `ζ_hE_{*,h}ε_0 = ζ_h`.
- §2.4: an additive `o(1)` in integrated moments does not give `(W_k)` pointwise in the thresholds, nor permit division by a small sector mass.
- §2.6: the local comparison requires connected edge sets and small filling energy. On the matched family the growing-family exponent is negative iff `α(3/2+C_F) < 27/5`. Lemma D is stated on the matched family only.
- §2.6(c3): `r ≤ CMn` with a lower requirement on `n` gives no lower bound on `r`; the claimed intrinsic Weyl-interlacing loss is withdrawn.
- Lemmas F, D address `h=1` only. `h ≥ 2`, including accidental pairs, has no estimate; `ζ_2` enters (2.3) at `j=2` with coefficient one.
- Corrected conditional statement (`fine_review.md`): with `(W_i)` on the event through `v_1 = β^δu_0⁴` in the vacuum and every relevant sector,
  `ζ_hE_{*,h}ε_k ≤ ζ_h Σ_{i=0}^k C_{i,h}(2v_1)^i/i! · (c_1β^{−δ})^{k−i}/(k−i)! + e^{−Vσ}R_{h+k}`;
  hence fine-tag errors through degree `4j` vanish ⇔ `ζ_h → 0` for each `1 ≤ h ≤ j`.

## one_scale_spectral_step.md, low_mode_coercivity.md

- `free_symbolic.py` (iv): `L/|d|² = 2 + ½(Σ_in_i⁴ − 1)r² + O(r⁴)`; the printed residual is the missing factor `½`. The statement `2+O(r²)` stands.
- Uniform free rank separation in §1 is withdrawn: at `N=486, ℓ=3, t=0.03` both counts equal `28392`; the free-symbol check concerns `D̄`, not `D_c`. `σ` differs between the rectangle tail (`β^{−1−1/440}`) and the spectral window (`1/[β(log β)²]`).
- Theorem 4 is superseded by the reviewer's min–max bound (no `Γ` term): for invertible `D`, `0<δ<1/2`,
  `k(t) ≤ rank Π_{τ_{2δ}}(D_c) + 2S_1(t)/δ`, `τ_{2δ} ≤ ℓt/(1−2δ)`,
  and the same for `ℓ ≥ 3` when `ker D ∩ ker Q = 0` (`coercivity_review.md`).
- Prop 6: "at most `4²` rectangles" needs a decomposition of the actual hierarchical paths; a full-site fourth moment does not give the same moment on block-root sublattices. (S-b) open.
- The trace coercivity estimate, flux obstruction and plaquette-tail bound are accepted.

## kappa_regime.md

- §1.6: the displayed relative error loses the exponential in `r_N`.
- §1.7: at `β = 4 log N`, `ΛL ≍ (8π² log N/3)^{1/3}N^{1−4π²/3}`; the factor `(8π² log N/3)^{1/3}` was omitted.

## perimeter_block_holonomy.md

- Prop 6.1(i): use `p = 2/3 + √3/(4π) < 0.8045`; keep the finite-volume term: `ρ ≥ σ'/cost − 1/V`; a site charge needs distinct sites.
- Theorems 5.1–5.2: conditional on Lemma G (or its joint form), with one common gauge for all dyadic paths in a box.
- §3.1: a joint generating-function bound does not imply independence.
