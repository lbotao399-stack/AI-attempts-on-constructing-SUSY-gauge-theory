import ChargeLimit.OneFieldBalance

/-! Exact dependence of the two finite actions on the current coefficients. The right action is conjugate-linear. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

variable (z y : ℂ) (i : Fin 2) (n : ℕ) (d : Paper.Field) (f : Test)

lemma direct_row (μ α : Fin 4) (g : Test) :
    Ward.current z y μ α g = z • Ward.current 1 0 μ α g + y • Ward.current 0 1 μ α g := by
  simp [Ward.current,Matrix.add_apply,Matrix.smul_apply,add_smul,
    Finset.sum_add_distrib,Finset.smul_sum,smul_smul]

lemma opposite_row (μ α : Fin 4) (g : Test) :
    Ward.currentAdj z y μ α g =
      star z • Ward.currentAdj 1 0 μ α g + star y • Ward.currentAdj 0 1 μ α g := by
  simp [Ward.currentAdj,Matrix.add_apply,Matrix.smul_apply,add_smul,star_mul',
    Finset.sum_add_distrib,Finset.smul_sum,smul_smul]

lemma left_row : actL z y i n d f = z • actL 1 0 i n d f + y • actL 0 1 i n d f := by
  unfold actL Ward.left
  rw [direct_row z y,Monomials.delta_first,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.smul_apply]

lemma right_row :
    actR z y i n d f = star z • actR 1 0 i n d f + star y • actR 0 1 i n d f := by
  unfold actR Ward.right
  rw [opposite_row z y,Monomials.delta_first,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.smul_apply]

open Realization

lemma gram_left (V : Kinematics T) (j : Fin 2) :
    gram (entry (vacuumNumber V)) (actL z y j n d f) (actL z y i n d f) =
      ⟪z • evaluation V (actL 1 0 j n d f) + y • evaluation V (actL 0 1 j n d f),
        z • evaluation V (actL 1 0 i n d f) + y • evaluation V (actL 0 1 i n d f)⟫_ℂ := by
  rw [← pairing,left_row z y j,left_row z y i]
  simp only [map_add,map_smul]

lemma gram_right (V : Kinematics T) (j : Fin 2) :
    gram (entry (vacuumNumber V)) (actR z y i n d f) (actR z y j n d f) =
      ⟪star z • evaluation V (actR 1 0 i n d f) + star y • evaluation V (actR 0 1 i n d f),
        star z • evaluation V (actR 1 0 j n d f) + star y • evaluation V (actR 0 1 j n d f)⟫_ℂ := by
  rw [← pairing,right_row z y i,right_row z y j]
  simp only [map_add,map_smul]

end ChargeLimit.OneField
