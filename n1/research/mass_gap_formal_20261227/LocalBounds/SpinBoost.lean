import LocalBounds.PauliBoost

/-!
# Arbitrary directional boosts from one strongly continuous spin action

The rapidity convention is that of Spectral.boost. On its domain the two
eigenvalues in the spin representation are u^(-1/2) and u^(1/2).
Values outside the unit-sphere, positive-u domain are immaterial.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix MatrixGroups ComplexConjugate InnerProductSpace
namespace XuGap
open Spectral Compose
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul

def Compose.halfCosh (u : ℝ) := ((Real.sqrt u)⁻¹ + Real.sqrt u)/2
def Compose.halfSinh (u : ℝ) := ((Real.sqrt u)⁻¹ - Real.sqrt u)/2

theorem Compose.half_difference {u : ℝ} (hu : 0 < u) : halfCosh u ^ 2 - halfSinh u ^ 2 = 1 := by
  have hp := Real.sqrt_pos.mpr hu
  unfold halfCosh halfSinh
  generalize Real.sqrt u = t at *
  field_simp
  ring

theorem Compose.half_product {u : ℝ} (hu : 0 < u) (v : ℝ) :
    halfCosh (u*v) = halfCosh u * halfCosh v + halfSinh u * halfSinh v ∧
    halfSinh (u*v) = halfCosh u * halfSinh v + halfSinh u * halfCosh v := by
  simp only [halfCosh,halfSinh,Real.sqrt_mul hu.le,_root_.mul_inv_rev]
  constructor <;> ring

theorem Compose.half_rapidity {u : ℝ} (hu : 0 < u) (t r : ℝ) :
    (halfCosh u ^ 2 + halfSinh u ^ 2) * t + 2*halfCosh u*halfSinh u*r =
      (u*(t-r)+(t+r)/u)/2 ∧
    2*halfCosh u*halfSinh u*t + 2*halfSinh u^2*r =
      ((t+r)/u-u*(t-r))/2-r := by
  have hs := Real.sq_sqrt hu.le
  have hp := Real.sqrt_pos.mpr hu
  unfold halfCosh halfSinh
  generalize Real.sqrt u = b at *
  rw [← hs]
  constructor <;> field_simp <;> ring

def Compose.spinBoost (n : Spatial) (u : ℝ) : SL2 := by
  classical
  exact if h : ‖n‖ = 1 ∧ 0 < u then
    ⟨boostMatrix n (halfCosh u) (halfSinh u),by
      rw [boost_matrix_det h.1,half_difference h.2,Complex.ofReal_one]⟩
    else 1

theorem Compose.spin_boost_val {n : Spatial} (hn : ‖n‖ = 1) {u : ℝ} (hu : 0 < u) :
    (spinBoost n u : Mat2) = boostMatrix n (halfCosh u) (halfSinh u) := by
  rw [spinBoost,dif_pos ⟨hn,hu⟩]

theorem Compose.spin_boost_one {n : Spatial} (hn : ‖n‖ = 1) : spinBoost n 1 = 1 := by
  apply Subtype.ext
  change (spinBoost n 1 : Mat2) = ((1 : SL2) : Mat2)
  rw [spin_boost_val hn one_pos,SpecialLinearGroup.coe_one,boost_matrix_formula]
  norm_num [halfCosh,halfSinh]

theorem Compose.spin_boost_product {n : Spatial} (hn : ‖n‖ = 1) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) : spinBoost n (u*v) = spinBoost n u * spinBoost n v := by
  apply Subtype.ext
  change (spinBoost n (u*v) : Mat2) = ((spinBoost n u * spinBoost n v : SL2) : Mat2)
  rw [SpecialLinearGroup.coe_mul,spin_boost_val hn hu,spin_boost_val hn hv,
    spin_boost_val hn (mul_pos hu hv),boost_matrix_mul hn,(half_product hu v).1,(half_product hu v).2]

theorem Compose.spin_boost_continuous {n : Spatial} (hn : ‖n‖ = 1) :
    ContinuousOn (spinBoost n) (Ioi 0) := by
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_induced_rng.mpr
  change Continuous (fun u : Ioi (0:ℝ) => (spinBoost n u.val : Mat2))
  have f : (fun u : Ioi (0:ℝ) => (spinBoost n u.val : Mat2)) =
      fun u => boostMatrix n (halfCosh u.val) (halfSinh u.val) :=
    funext fun u => spin_boost_val hn u.property
  rw [f]
  have h : Continuous (fun u : Ioi (0:ℝ) => Real.sqrt u.val) :=
    Real.continuous_sqrt.comp continuous_subtype_val
  have k := h.inv₀ (fun u => (Real.sqrt_pos.mpr u.property).ne')
  exact continuous_pauli.comp (merge.continuous.comp
    (((k.add h).div_const 2).prodMk (((k.sub h).div_const 2).smul continuous_const)))

theorem Compose.spin_boost_test {n : Spatial} (hn : ‖n‖ = 1) {u : ℝ} (hu : 0 < u) (p : Four) :
    spinTest (spinBoost n u) (merge p) = merge (Spectral.boost n u p) := by
  have e : (boostMatrix n (halfCosh u) (halfSinh u))ᴴ =
      boostMatrix n (halfCosh u) (halfSinh u) := pauli_hermitian _
  apply pauli_injective
  rw [pauli_test,spin_boost_val hn hu,e,boost_matrix_four hn p _ _ (half_difference hu),
    (half_rapidity hu _ _).1,(half_rapidity hu _ _).2]
  rfl

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace X] {ν : Measure X} {S : Spectral.Model H ν}
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}

def Compose.spinBoosts (action : ∀ x, m.U x = S.U (-x)) (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v)) :
    Spectral.Boosts S where
  V n u := T (spinBoost n u)
  unit n hn v := by rw [spin_boost_one hn,unit]
  mul n hn u t hu ht v := by rw [spin_boost_product hn hu ht,mul]
  strong n hn v := (strong v).comp_continuousOn (spin_boost_continuous hn)
  cov n hn u hu x v := by
    have h := motion (spinBoost n u) (-merge x) v
    rw [action,action,map_neg,neg_neg,neg_neg,Model.U,Model.U,split_four,
      spin_boost_test hn hu,split_four] at h
    exact h

#print axioms XuGap.Compose.half_difference
#print axioms XuGap.Compose.half_product
#print axioms XuGap.Compose.half_rapidity
#print axioms XuGap.Compose.spin_boost_val
#print axioms XuGap.Compose.spin_boost_one
#print axioms XuGap.Compose.spin_boost_product
#print axioms XuGap.Compose.spin_boost_continuous
#print axioms XuGap.Compose.spin_boost_test
end XuGap
