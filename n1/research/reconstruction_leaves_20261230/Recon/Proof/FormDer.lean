import Recon.Proof.WordDeriv
import Recon.Proof.FormTaylor
import Recon.Proof.HeatCalculus
import Recon.Proof.WordDensity

/-! # The node `FormDer`

The derivative of the form in the direction `μ` is again a bounded form, so it is enough to compute it between words. There it is the derivative of the density of the
word. A Euclidean time `t` is `e^{-tH}` and a real time is `e^{itH}`: this gives the factor `-i`. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology ComplexConjugate
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H) {κ : ℝ → Test} (L : HeatLaws U κ)
  {P : ℝ → H →L[ℂ] H} (p : PointForm U κ P)

omit [CompleteSpace H] in
theorem trans_deriv (e : E4) (v : U.smooth) : HasDerivAt (fun t : ℝ => U.trans (-(t • e)) (v : H)) (-(U.gen e v : H)) 0 := by
  have a : HasDerivAt (fun t : ℝ => -(t • e)) (-e) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).neg
  have b := (Energy.gen_hasFDerivAt U v)
  have := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) b a (by simp)
  simpa [PoincareRep.gen] using this

/-- `e_μ · generator` of a heat vector as a bounded operator. -/
def genHeat (κ : ℝ → Test) (μ : Fin 4) (δ : ℝ) : H →L[ℂ] H := (if μ = 0 then I else -I) • Band.smear U (Band.mom μ (κ δ))

theorem genHeat_apply (μ : Fin 4) (δ : ℝ) (v : H) (w : U.smooth) (h : (w : H) = heat U κ δ v) :
    (U.gen (EuclideanSpace.single μ 1) w : H) = genHeat U κ μ δ v := by
  rw [genHeat, ContinuousLinearMap.smul_apply, ← Band.P_smear U μ (κ δ) v w h, PoincareRep.P]
  simp only [LinearMap.smul_apply, Submodule.coe_smul, smul_smul]
  split_ifs <;> simp

/-- The derivative of the form `P (2δ)` in the direction `μ`. -/
def derOp (κ : ℝ → Test) (P : ℝ → H →L[ℂ] H) (μ : Fin 4) (δ : ℝ) : H →L[ℂ] H :=
  -((genHeat U κ μ δ).adjoint ∘L P δ ∘L heat U κ δ + (heat U κ δ).adjoint ∘L P δ ∘L genHeat U κ μ δ)

theorem inner_derOp (μ : Fin 4) (δ : ℝ) (u v : H) : ⟪u, derOp U κ P μ δ v⟫_ℂ =
    ⟪-genHeat U κ μ δ u, P δ (heat U κ δ v)⟫_ℂ + ⟪heat U κ δ u, P δ (-genHeat U κ μ δ v)⟫_ℂ := by
  simp only [derOp, ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, inner_neg_right, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, inner_neg_left, map_neg]
  ring

include L p in
theorem form_hasDeriv (μ : Fin 4) {ε : ℝ} (hε : 0 < ε) (u v : H) :
    HasDerivAt (fun t : ℝ => ⟪U.trans (-(t • EuclideanSpace.single μ (1 : ℝ))) u, P ε (U.trans (-(t • EuclideanSpace.single μ (1 : ℝ))) v)⟫_ℂ)
      ⟪u, derOp U κ P μ (ε / 2) v⟫_ℂ 0 := by
  have h2 : 0 < ε / 2 := half_pos hε
  let s (v : H) : U.smooth := ⟨heat U κ (ε / 2) v, L.mem _ v⟩
  have a (v : H) := trans_deriv U (EuclideanSpace.single μ (1 : ℝ)) (s v)
  have b := (a u).inner ℂ (((P (ε / 2)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (a v))
  have z (v : H) : U.trans (-((0 : ℝ) • EuclideanSpace.single μ (1 : ℝ))) v = v := by
    have := (U.trans 0).injective (by rw [← U.trans_add, add_zero] : U.trans 0 (U.trans 0 v) = U.trans 0 v)
    simpa using this
  refine (b.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  · simp only [Function.comp_apply, z, genHeat_apply U μ (ε / 2) _ (s _) rfl, ContinuousLinearMap.coe_restrictScalars']
    rw [inner_derOp, add_comm]
  · simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', s, ← L.trans]
    rw [form_heat U L p h2 h2, add_halves]

end

theorem formDer : FormDer := by
  intro S G o ax K U ac sp κ hκ V μ P Q pP pQ rP rQ ε hε u v
  have L := heatCalculus K.H U sp κ hκ
  set e : E4 := EuclideanSpace.single μ (1 : ℝ) with he
  set c : ℂ := if μ = 0 then -I else 1 with hc
  suffices q : derOp U κ P μ (ε / 2) = c • Q ε by
    have := form_hasDeriv U L pP μ hε u v
    rwa [q, ContinuousLinearMap.smul_apply, inner_smul_right] at this
  refine Label.ext_words fun F M pF pM => ?_
  rw [ContinuousLinearMap.smul_apply, inner_smul_right]
  have h2 : 0 < ε / 2 := half_pos hε
  have e2 : 2 * (ε / 2) = ε := by ring
  have mv (F : Wd) : Moved (ε • e0) F (Near.shw (ε • e0) F) := Near.shw_moved _ F
  have mv' (F : Wd) : Moved ((2 * (ε / 2)) • e0) F (Near.shw (ε • e0) F) := by rw [e2]; exact mv F
  have small {x : E4} (h : |x 0| < ε / 2) : |x 0| < ε := by linarith
  have rF := WordSpaceForm.reflected o (Near.shw (ε • e0) F)
  obtain ⟨w, cw, hw⟩ := wordDensity S G o ax V ε hε F _ _ M _ pF (mv F) rF pM (mv M)
  obtain ⟨cd, hd⟩ := Der.density_der ax μ cw (fun h ch s => Label.slab_ordered hε pF (mv F) rF pM (mv M) V ch s) hw
  have A := formAtWords heatCalculus S G o ax K U ac sp κ hκ
  have at1 := (A V P pP rP (ε / 2) h2 F _ _ M _ pF (mv' F) rF pM (mv' M) w (cw.continuousOn.mono fun x hx => small hx)
    fun h ch s => hw h ch fun x hx => small (s x hx)).1
  have at2 := (A _ Q pQ rQ (ε / 2) h2 F _ _ M _ pF (mv' F) rF pM (mv' M) _ (cd.mono fun x hx => small hx)
    fun h ch s => hd h ch fun x hx => small (s x hx)).2
  rw [e2] at at2
  rw [← at2]
  have dw : HasDerivAt (fun t : ℝ => w (t • e)) (fderiv ℝ w 0 e) 0 := by
    have := ((cw.contDiffAt ((slab_open ε).mem_nhds (by simpa using hε))).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt (x := (0 : E4)) e
    simpa [HasLineDerivAt] using this
  have near : ∀ᶠ t : ℝ in 𝓝 0, |t| < ε / 2 := (show Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) from _root_.continuous_abs.tendsto' 0 0 abs_zero).eventually (gt_mem_nhds h2)
  have form := form_heat U L pP h2 h2
  by_cases m0 : μ = 0
  · -- time
    have hc' : c = -I := by rw [hc, if_pos m0]
    have ee : e = e0 := by rw [he, m0]; rfl
    have s0 (t : ℝ) : space (t • e) = 0 := by rw [ee]; simp [space, e0]
    have t0 (t : ℝ) : (t • e) 0 = t := by rw [ee]; simp [e0]
    have u0 (v : K.H) : U.trans 0 v = v := (U.trans 0).injective (by rw [← U.trans_add, add_zero])
    have g (v : K.H) : (U.P 0 ⟨heat U κ (ε / 2) v, L.mem _ v⟩ : K.H) = (-I) • genHeat U κ 0 (ε / 2) v := by
      rw [genHeat, ContinuousLinearMap.smul_apply, ← Band.P_smear U 0 (κ (ε / 2)) v ⟨heat U κ (ε / 2) v, L.mem _ v⟩ rfl, if_pos rfl, smul_smul]; simp
    have a1 (v : K.H) : HasDerivAt (fun t : ℝ => heat U κ (ε / 2 + t) v) (I • genHeat U κ 0 (ε / 2) v) 0 := by
      have := (L.deriv (ε / 2) h2 v)
      rw [g, neg_smul, neg_neg] at this
      exact HasDerivAt.comp_const_add (ε / 2) 0 (by simpa using this)
    have a2 (v : K.H) : HasDerivAt (fun t : ℝ => heat U κ (ε / 2 - t) v) (-(I • genHeat U κ 0 (ε / 2) v)) 0 := by
      have := (L.deriv (ε / 2) h2 v)
      rw [g, neg_smul, neg_neg] at this
      exact HasDerivAt.comp_const_sub (ε / 2) 0 (by simpa using this)
    have b := (a1 (K.cls F)).inner ℂ (((P (ε / 2)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (a2 (K.cls M)))
    have r := dw.unique (b.congr_of_eventuallyEq (by
      filter_upwards [near] with t ht
      rw [at1 _ (by rwa [t0]), s0, t0, neg_zero, u0, u0]; rfl))
    rw [r, hc', inner_derOp, m0]
    simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', add_zero, sub_zero, map_neg, map_smul, inner_neg_left, inner_neg_right,
      inner_smul_left, inner_smul_right, conj_I]
    linear_combination -(⟪genHeat U κ 0 (ε / 2) (K.cls F), P (ε / 2) (heat U κ (ε / 2) (K.cls M))⟫_ℂ
      + ⟪heat U κ (ε / 2) (K.cls F), P (ε / 2) (genHeat U κ 0 (ε / 2) (K.cls M))⟫_ℂ) * I_mul_I
  · -- space
    have t0 (t : ℝ) : (t • e) 0 = 0 := by simp [he, Ne.symm m0]
    have s0 (t : ℝ) : space (t • e) = t • e := by rw [space, t0, zero_smul, sub_zero]
    rw [hc, if_neg m0, one_mul]
    refine (form_hasDeriv U L pP μ hε (K.cls F) (K.cls M)).unique (dw.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    show _ = w (t • e)
    rw [at1 _ (by rw [t0]; simpa using h2), s0, t0, add_zero, sub_zero, form, add_halves]

end Recon
