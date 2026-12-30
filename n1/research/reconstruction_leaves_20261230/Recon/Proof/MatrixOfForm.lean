import Recon.Proof.HeatFlow
import Recon.Proof.FormAtWords
import Recon.Proof.WordSmooth

/-! # The node `MatrixOfForm`

The words `F, L` are `F₀, L₀` moved by `2ε`. With `u_F z = e^{izH} [F₀]` and `u_L z = e^{izH} [L₀]` the function is
`w z y = ⟪U(-y) u_F(-z̄ + iε), P ε U(-y) u_L(-z + iε)⟫`. For `z = x₀` it is the integrand of `Gives`, for `z = i x₀` that of `Represents`. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology ComplexConjugate
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon
namespace Matrix

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The bra of an antiholomorphic vector is holomorphic. -/
theorem bra_deriv {u : ℂ → H} {u' : H} {z c : ℂ} (h : HasDerivAt u u' (-conj z + c)) :
    HasDerivAt (fun z => innerSL ℂ (u (-conj z + c))) (innerSL ℂ (-u')) z := by
  have q : Tendsto (fun z : ℂ => -conj z + c) (𝓝 z) (𝓝 (-conj z + c)) :=
    (continuous_conj.neg.add continuous_const).tendsto z
  rw [hasDerivAt_iff_isLittleO] at h ⊢
  refine Asymptotics.IsLittleO.of_norm_norm (((h.comp_tendsto q).norm_norm).congr (fun x => ?_) fun x => ?_)
  · have e : innerSL ℂ (u (-conj x + c)) - innerSL ℂ (u (-conj z + c)) - (x - z) • innerSL ℂ (-u') =
        innerSL ℂ (u (-conj x + c) - u (-conj z + c) - (-conj x + c - (-conj z + c)) • u') := by
      ext w
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, innerSL_apply, inner_sub_left,
        inner_smul_left, inner_neg_left, map_sub, map_add, map_neg, conj_conj, smul_eq_mul]
      ring
    rw [e, innerSL_apply_norm]; rfl
  · simp only [Function.comp_apply]
    rw [show -conj x + c - (-conj z + c) = -conj (x - z) by rw [map_sub]; ring, norm_neg, RCLike.norm_conj]

theorem trans_continuousOn (U : PoincareRep H) {X : Type} [TopologicalSpace X] {s : Set X} {v : X → H} {y : X → E4}
    (cv : ContinuousOn v s) (cy : ContinuousOn y s) : ContinuousOn (fun x => U.trans (y x) (v x)) s := by
  intro a ha
  have h1 := cv a ha
  have h2 : Tendsto (fun x => U.trans (y x) (v a)) (𝓝[s] a) (𝓝 (U.trans (y a) (v a))) := ((U.trans_continuous _).tendsto _).comp (cy a ha)
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero] at *
  rw [tendsto_iff_norm_sub_tendsto_zero] at h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) (by simpa using h1.add h2)
  calc _ = ‖U.trans (y x) (v x - v a) + (U.trans (y x) (v a) - U.trans (y a) (v a))‖ := by rw [map_sub]; congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (by rw [LinearIsometryEquiv.norm_map])

end

/-- The point `(0, y)`. -/
def sp (y : Fin 3 → ℝ) : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (Fin.cons 0 y)

theorem sp_continuous : Continuous sp :=
  (PiLp.continuous_equiv_symm 2 _).comp (Continuous.finCons continuous_const continuous_id)

theorem sp_space (x : E4) : sp (fun j => x j.succ) = space x := by
  ext μ
  refine Fin.cases ?_ (fun j => ?_) μ <;> simp [sp, space, e0, Fin.succ_ne_zero]

theorem back_positive {δ : ℝ} {F : Wd} (h : Positive F) (g : ∀ p ∈ F, ∀ x ∈ tsupport p.2, δ < x 0) : Positive (Near.shw (-(δ • e0)) F) :=
  ⟨Near.shw_ordered h.1, fun p hp x hx => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := g q hq _ (Near.sh_support hx)
    simp [e0] at this
    linarith⟩

end Matrix

open Matrix

/-- **The node `MatrixOfForm`.** -/
theorem matrixOfForm : MatrixOfForm := by
  intro S G o ax K U ac hsp κ hκ V P φ _ rP _ gv F F' L pF pL rF
  have hl := heatCalculus K.H U hsp κ hκ
  obtain ⟨δ, d0, hδ⟩ := positive_gap (F := F ++ L) (fun p hp => (List.mem_append.1 hp).elim (pF.1.1 p) (pL.1.1 p))
    fun p hp => (List.mem_append.1 hp).elim (pF.2 p) (pL.2 p)
  obtain ⟨ε, rfl⟩ : ∃ ε, δ = 2 * ε := ⟨δ / 2, by ring⟩
  have e0' : 0 < ε := by linarith
  have pF₀ := back_positive pF fun p hp => hδ p (List.mem_append_left _ hp)
  have pL₀ := back_positive pL fun p hp => hδ p (List.mem_append_right _ hp)
  have mF := Near.shw_back ((2 * ε) • e0) F
  have mL := Near.shw_back ((2 * ε) • e0) L
  have eF := wordHeat S G o ax K U ac hsp κ hκ _ d0 _ _ pF₀ mF
  have eL := wordHeat S G o ax K U ac hsp κ hκ _ d0 _ _ pL₀ mL
  set F₀ := Near.shw (-((2 * ε) • e0)) F
  set L₀ := Near.shw (-((2 * ε) • e0)) L
  obtain ⟨f, df, hf⟩ := heatFlow K.H U hsp κ hκ (K.cls F₀)
  obtain ⟨l, dl, hl'⟩ := heatFlow K.H U hsp κ hκ (K.cls L₀)
  have up : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have iF {z : ℂ} (h : |z.im| < ε) : 0 < (-conj z + ε * I).im := by have := abs_lt.1 h; simp; linarith
  have iL {z : ℂ} (h : |z.im| < ε) : 0 < (-z + ε * I).im := by have := abs_lt.1 h; simp; linarith
  have t0 (v : K.H) : U.trans 0 v = v := (U.trans 0).injective (by rw [← U.trans_add, add_zero])
  refine ⟨ε, e0', fun z y => ⟪U.trans (-sp y) (f (-conj z + ε * I)), P ε (U.trans (-sp y) (l (-z + ε * I)))⟫_ℂ, ?_, fun y => ?_,
    fun h _ v hv => ?_, fun h ch hs => ?_⟩
  · have cs : Continuous fun p : ℂ × (Fin 3 → ℝ) => -sp p.2 := (sp_continuous.comp continuous_snd).neg
    refine (trans_continuousOn U ?_ cs.continuousOn).inner (𝕜 := ℂ) ((P ε).continuous.comp_continuousOn (trans_continuousOn U ?_ cs.continuousOn))
    · exact df.continuousOn.comp ((continuous_conj.comp continuous_fst).neg.add continuous_const).continuousOn fun p hp => iF hp
    · exact dl.continuousOn.comp (by fun_prop) fun p hp => iL hp
  · intro z hz
    let T : K.H →L[ℂ] K.H := (U.trans (-sp y)).toContinuousLinearEquiv.toContinuousLinearMap
    have a := bra_deriv (T.hasFDerivAt.comp_hasDerivAt _ (df.differentiableAt (up.mem_nhds (iF hz))).hasDerivAt)
    have b : DifferentiableAt ℂ (fun z => P ε (T (l (-z + ε * I)))) z :=
      ((P ε).comp T).differentiableAt.comp z ((dl.differentiableAt (up.mem_nhds (iL hz))).comp z (by fun_prop))
    exact (a.differentiableAt.clm_apply b).differentiableWithinAt
  · have g := gv h ε e0' (heat U κ ε (K.cls F₀)) (heat U κ ε (K.cls L₀)) v (by rw [hv, eL, hl.add ε e0' ε e0', two_mul])
    rw [hl.add ε e0' ε e0', ← two_mul, ← eF] at g
    rw [g]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have s : -x = -space x + (-x 0) • e0 := by unfold space; module
    have a : -conj ((x 0 : ℝ) : ℂ) + ε * I = ((-x 0 : ℝ) : ℂ) + ε * I := by rw [conj_ofReal]; push_cast; rfl
    have b : -((x 0 : ℝ) : ℂ) + ε * I = ((-x 0 : ℝ) : ℂ) + ε * I := by push_cast; rfl
    simp only [sp_space]
    rw [a, b, hf _ _ e0', hl' _ _ e0', ← U.trans_add, ← U.trans_add, ← s]
  · rw [rP ε e0' F₀ F F' L₀ L pF₀ mF rF pL₀ mL h ch hs]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases z : h x = 0
    · simp only [z, zero_mul]
    have b := abs_lt.1 (hs x (subset_tsupport _ z))
    have a1 : -conj ((x 0 : ℂ) * I) + ε * I = ((0 : ℝ) : ℂ) + ((ε + x 0 : ℝ) : ℂ) * I := by
      rw [map_mul, conj_ofReal, conj_I]; push_cast; ring
    have a2 : -((x 0 : ℂ) * I) + ε * I = ((0 : ℝ) : ℂ) + ((ε - x 0 : ℝ) : ℂ) * I := by push_cast; ring
    simp only [sp_space]
    rw [a1, a2, hf _ _ (by linarith), hl' _ _ (by linarith), zero_smul, t0, t0, hl.trans, hl.trans]

example : MatrixOfForm := matrixOfForm

end Recon
