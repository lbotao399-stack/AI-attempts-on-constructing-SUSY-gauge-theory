import LocalBounds.WeylLaw

/-!
# The companion spin line for the original boost

The signed half-weight is determined with the same spin action
and the same physical axis as for the first line.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

open Compose Spectral
attribute [local instance] spinTopology

variable {g : Generators m} {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {P : PointFamily m Λ} (q : Charges g P.grade)
    (T : SL2 → H ≃ₗᵢ[ℂ] H) (unit : ∀ v, T 1 v = v)
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (cov : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {K u ρ L : ℝ} {n : Spatial}
    {v : ℂ} {I : Finset UniformGradient.Chart} {M R : ℝ} {d : ℕ}
    {W : ℕ → Ops D}
open UniformGradient

open Asymptotics
local notation "lo" => 𝓝[>] (0:ℝ)


open scoped Matrix MatrixGroups

theorem companion_pauli (z : Z) :
    spinorProduct (spatialPauli (rayAxis z)) (perp z) =
      -(direction z 0 : ℂ) • perp z := by
  have h₀ : merge (0,rayAxis z) 0 = 0 := rfl
  have h₁ : merge (0,rayAxis z) 1 = direction z 1 := rfl
  have h₂ : merge (0,rayAxis z) 2 = direction z 2 := rfl
  have h₃ : merge (0,rayAxis z) 3 = direction z 3 := rfl
  apply Prod.ext <;> apply Complex.ext <;>
    simp [spinorProduct,spatialPauli,pauli,h₀,h₁,h₂,h₃,direction,ray,perp,
      UniformGradient.axis,symbol,bar,EuclideanSpace.single_apply] <;> ring

theorem companion_weight {z : Z} (hz : direction z 0 = 1) (he : 0 < e) :
    packetWeight (-(1/2)) e • pullSpinor (Compose.spinBoost (rayAxis z) e) (perp z) =
      perp z := by
  have h : (boostMatrix (rayAxis z) (halfCosh e) (halfSinh e))ᴴ =
      boostMatrix (rayAxis z) (halfCosh e) (halfSinh e) := pauli_hermitian _
  have a : halfCosh e - halfSinh e = √e := by unfold halfCosh halfSinh; ring
  have b : packetWeight (-(1/2)) e * (↑(√e):ℂ) = 1 := by
    rw [← packet_half he,← packet_add,neg_add_cancel]
    simp [packetWeight]
  rw [pullSpinor,spin_boost_val (ray_axis_unit hz) he,h,boost_spinor_product,
    companion_pauli,hz,Complex.ofReal_one,neg_smul,one_smul,smul_neg,← sub_eq_add_neg,
    ← sub_smul,← Complex.ofReal_sub,a,smul_smul,b,one_smul]

theorem companion_dotted (law : dottedLaw q T) (p : Probe I) :
    actionWeight (fun n e => T (Compose.spinBoost n e)) (rayAxis p.spinor) (-(1/2))
      (rayOp q (perp p.spinor)).dagger.act := by
  rw [ray_dagger]
  intro e he u w hu
  let G := Compose.spinBoost (rayAxis p.spinor) e
  let z := perp p.spinor
  have h := law G z u w hu
  have ey : packetWeight (-(1/2)) e • pullSpinor G z = z :=
    companion_weight p.normalized.1 he.1
  change T G (spinCharge q.physical z u) =
    packetWeight (-(1/2)) e • (spinCharge q.physical z w : H)
  rw [h,← map_smul]
  apply congrArg (T G)
  have c := congrArg (spinCharge q.physical) ey
  rw [dotted_scale] at c
  exact congrArg Subtype.val (DFunLike.congr_fun c.symm u)

include unit mul strong cov in
theorem companion_weights (law : dottedLaw q T) (p : Probe I) :
    let U := fun n e => T (Compose.spinBoost n e)
    let Q := rayOp q (perp p.spinor)
    actionWeight U (rayAxis p.spinor) (-(1/2)) Q.act ∧
    actionWeight U (rayAxis p.spinor) (-(1/2)) Q.dagger.act := by
  obtain ⟨X,ms,μ,S,action⟩ := translation_model g q.positive
  let B := spinBoosts action T unit mul strong cov
  have h := companion_dotted q T law p
  have k := adjoint_weight s (rayOp q (perp p.spinor)).dagger
    (fun e he v => boost_domain g B action (probe_axis p) he.1 v) h
  rw [Ops.involution] at k
  exact ⟨k,h⟩

#print axioms XuGap.EnergyUnits.companion_pauli
#print axioms XuGap.EnergyUnits.companion_weight
#print axioms XuGap.EnergyUnits.companion_dotted
#print axioms XuGap.EnergyUnits.companion_weights
end EnergyUnits
end XuGap
