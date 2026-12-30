import XuGap.ConeGeometry

/-!
# Small rotations with two prescribed transverse coordinates

Compose two plane reflections. This chooses the continuous
branch at the north pole, where their product is the identity.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

open scoped InnerProductSpace

def capAxis (u v : ℝ) : Spatial :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![u,v,√(1-u^2-v^2)]

def capTurn (u v : ℝ) : Spatial ≃ₗᵢ[ℝ] Spatial :=
  (Submodule.span ℝ {pole})ᗮ.reflection.trans
    (Submodule.span ℝ {-pole-capAxis u v})ᗮ.reflection

theorem pole_norm : ‖pole‖ = 1 := by simp [pole]

theorem capAxis_zero : capAxis 0 0 = pole := by
  ext i
  fin_cases i <;> simp [capAxis,pole]

theorem capAxis_norm {u v : ℝ} (h : u^2+v^2 ≤ 1) :
    ‖capAxis u v‖ = 1 := by
  have a := spatial_sq (capAxis u v)
  change ‖capAxis u v‖^2 = u^2 + v^2 + √(1-u^2-v^2)^2 at a
  rw [Real.sq_sqrt (by linarith : 0 ≤ 1-u^2-v^2)] at a
  nlinarith [norm_nonneg (capAxis u v)]

theorem capTurn_axis {u v : ℝ} (h : u^2+v^2 ≤ 1) :
    capTurn u v pole = capAxis u v := by
  rw [capTurn,LinearIsometryEquiv.trans_apply,
    Submodule.reflection_orthogonal_apply (Submodule.span ℝ {pole}),
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self pole)]
  exact Submodule.reflection_sub (by rw [norm_neg,pole_norm,capAxis_norm h])

theorem capTurn_zero (p : Spatial) : capTurn 0 0 p = p := by
  have he : Submodule.span ℝ {-pole-capAxis 0 0} = Submodule.span ℝ {pole} := by
    rw [capAxis_zero,show -pole-pole = (-2:ℝ) • pole by
      rw [neg_smul,two_smul]; abel]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num : (-2:ℝ) ≠ 0)) _
  simp only [capTurn,LinearIsometryEquiv.trans_apply,he,Submodule.reflection_reflection]

theorem capAxis_cont : Continuous (fun a : ℝ × ℝ => capAxis a.1 a.2) := by
  unfold capAxis
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd
  · exact ((continuous_const.sub (continuous_fst.pow 2)).sub (continuous_snd.pow 2)).sqrt

end XuGap
