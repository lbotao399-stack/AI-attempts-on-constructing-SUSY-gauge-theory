import GapAverage.Nodes
import GapFromTarget.Dictionary.Data

/-!
# Vectors and fields in a frame

For `fr : Frame … F K`: the smooth vectors of `K` are the domain of `F`, and energy, momentum and fields agree.
-/

noncomputable section
open Complex MeasureTheory Filter Matrix GoT
open Paper (Space Field)
open TargetReconstruction (Ops Wightman Regular)
open GapFromTarget GapFromTarget.Dictionary
open scoped Topology InnerProductSpace SchwartzMap ContDiff ComplexConjugate

namespace GapAverage.Frames

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {j : (Field → ℂ) →ₗ[ℂ] V} {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {N : Names V}
  {F : TargetReconstruction.Theory V} {K : GoT.Theory}

theorem mem_smooth (fr : Frame o j d δ δstar N F K) (hF : Wightman o F) (hr : Regular F) (ψ : F.H) : fr.i ψ ∈ K.U.smooth ↔ ψ ∈ F.domain := by
  rw [smooth_eq hF hr]
  have e : (fun x => K.U.trans x (fr.i ψ)) = fun x => fr.i ((rep hF).trans x ψ) := funext fun x => fr.trans x ψ
  change ContDiff ℝ ∞ (fun x => K.U.trans x (fr.i ψ)) ↔ ContDiff ℝ ∞ fun x => (rep hF).trans x ψ
  rw [e]
  constructor
  · intro h
    have := (fr.i.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp h
    simpa [Function.comp_def] using this
  · exact fun h => (fr.i.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp h

/-- The domain of `F` is the space of smooth vectors of `K`. -/
def e (fr : Frame o j d δ δstar N F K) (hF : Wightman o F) (hr : Regular F) : F.domain ≃ₗ[ℂ] K.U.smooth where
  toFun ψ := ⟨fr.i ψ, (mem_smooth fr hF hr ψ).2 ψ.2⟩
  invFun χ := ⟨fr.i.symm χ, (mem_smooth fr hF hr _).1 (by rw [LinearIsometryEquiv.apply_symm_apply]; exact χ.2)⟩
  left_inv ψ := Subtype.ext (fr.i.symm_apply_apply _)
  right_inv χ := Subtype.ext (fr.i.apply_symm_apply _)
  map_add' ψ χ := Subtype.ext (map_add fr.i _ _)
  map_smul' c ψ := Subtype.ext (map_smul fr.i _ _)

@[simp] theorem e_coe (fr : Frame o j d δ δstar N F K) (hF : Wightman o F) (hr : Regular F) (ψ : F.domain) : (e fr hF hr ψ : K.H) = fr.i ψ := rfl

theorem inner_e (fr : Frame o j d δ δstar N F K) (hF : Wightman o F) (hr : Regular F) (ψ χ : F.domain) :
    ⟪(e fr hF hr ψ : K.H), (e fr hF hr χ : K.H)⟫_ℂ = ⟪(ψ : F.H), (χ : F.H)⟫_ℂ := fr.i.inner_map_map _ _

theorem vacuum_e (fr : Frame o j d δ δstar N F K) (hF : Wightman o F) (hr : Regular F) : K.Ω = e fr hF hr ⟨F.vacuum, hF.vacuum_mem⟩ := Subtype.ext fr.vacuum

theorem field_e (fr : Frame o j d δ δstar N F K) (hF : Wightman o F) (hr : Regular F) (v : V) (h : GoT.Test) (ψ : F.domain) :
    K.field (fr.q v) h (e fr hF hr ψ) = e fr hF hr (F.field v (pull h) ψ) :=
  Subtype.ext (fr.field v (pull h) h (fun x => (pull_apply h x).symm) ψ _ rfl)

theorem gen_e (fr : Frame o j d δ δstar N F K) (hF : Wightman o F) (hr : Regular F) (x : GoT.E4) (ψ : F.domain) :
    (K.U.gen x (e fr hF hr ψ) : K.H) = fr.i ((rep hF).gen x (dom hF hr ψ)) := by
  change fderiv ℝ (fun y => K.U.trans y (fr.i ψ)) 0 x = fr.i (fderiv ℝ (fun y => (rep hF).trans y ψ) 0 x)
  have h : (fun y => K.U.trans y (fr.i ψ)) = (fr.i.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) ∘ fun y => (rep hF).trans y ψ :=
    funext fun y => fr.trans y ψ
  have c : ContDiff ℝ ∞ fun y => (rep hF).trans y (ψ : F.H) := (dom hF hr ψ).2
  have k : DifferentiableAt ℝ (fun y => (rep hF).trans y (ψ : F.H)) 0 := (c.differentiable (by simp)) 0
  rw [h, ((fr.i.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp 0 k.hasFDerivAt).fderiv]
  rfl

/-- Energy and momentum agree. -/
theorem P_e (fr : Frame o j d δ δstar N F K) (hF : Wightman o F) (hr : Regular F) (μ : Fin 4) (ψ : F.domain) :
    (K.U.P μ (e fr hF hr ψ) : K.H) = fr.i (F.momentum (index μ) ψ) := by
  rw [← momentum hF hr μ ψ]
  simp only [PoincareRep.P, LinearMap.smul_apply, Submodule.coe_smul, map_smul, gen_e]

/-- The powers of the energy agree. -/
theorem energy_e (fr : Frame o j d δ δstar N F K) (hF : Wightman o F) (hr : Regular F) (k : ℕ) (ψ : F.domain) :
    (K.U.energy k (e fr hF hr ψ) : K.H) = fr.i ((rep hF).energy k (dom hF hr ψ)) := by
  induction k generalizing ψ with
  | zero => rfl
  | succ k ih =>
    have step : (1 + K.U.P 0) (e fr hF hr ψ) = e fr hF hr ((dom hF hr).symm ((1 + (rep hF).P 0) (dom hF hr ψ))) := by
      refine Subtype.ext ?_
      change fr.i ψ + (K.U.P 0 (e fr hF hr ψ) : K.H) = fr.i ((ψ : F.H) + ((rep hF).P 0 (dom hF hr ψ) : F.H))
      rw [P_e, map_add, momentum]
    simp only [PoincareRep.energy, pow_succ, Module.End.mul_apply] at ih ⊢
    rw [step, ih, LinearEquiv.apply_symm_apply]

end GapAverage.Frames
