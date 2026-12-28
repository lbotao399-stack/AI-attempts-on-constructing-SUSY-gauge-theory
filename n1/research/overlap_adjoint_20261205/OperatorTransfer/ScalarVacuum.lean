import ChiralPair

/-!
# Determine the scalar subtraction from one packet

All test functions have the original real spacetime measure.
The scalar vacuum expectation of the packet needs no choice of
phase or branch of a square root.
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


open Compose
open scoped InnerProduct
variable {g : Generators m} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {M : PointMultiplet q.physical V τ} {encode : Hook.S → τ}
    {l : Λ} {v : ℂ}


theorem packet_mass (a : Packet) (j : ℕ) :
    (∫ x, (hookTests.val (a.probe hookTests j) x : ℂ)) = 1 := by
  have dim : Module.finrank ℝ Spacetime = 4 := by simp [Spacetime,Module.finrank_pi_fintype]
  have h := Measure.integral_comp_inv_smul_of_nonneg volume a.p.f (a.pos j).le
  rw [dim] at h
  rw [integral_complex_ofReal,a.evaluates]
  unfold Packet.kernel
  rw [integral_smul,h,a.p.mass,inv_smul_smul₀ (pow_ne_zero 4 (a.pos j).ne'),Complex.ofReal_one]

def scalar_vacuum (M : PointMultiplet q.physical V τ) (encode : Hook.S → τ) (a : Packet) :=
  ⟪s.Ω,(M.fz (encode (a.probe hookTests 0))).scalar s.Ω⟫_ℂ

theorem scalar_average (h : ∀ f : hookTests.compact,
    (P.read g q.positive hookTests l f).act = scalarTest M encode v f)
    (f : hookTests.compact) :
    ⟪s.Ω,(M.fz (encode f)).scalar s.Ω⟫_ℂ =
      ((P.point l).form s.Ω s.Ω + v) * ∫ x, (hookTests.val f x : ℂ) := by
  have hx (x) : m.move x s.Ω = s.Ω := Subtype.ext (ground_fixed g x)
  have reg : (P.point l).regular.form s.Ω s.Ω = (P.point l).form s.Ω s.Ω :=
    (P.point l).regular_fixed zero_le_one (s.fix zero_le_one) (s.fix zero_le_one)
  have eq : ⟪s.Ω,(P.read g q.positive hookTests l f).act s.Ω⟫_ℂ =
      (∫ x, (hookTests.val f x : ℂ)) * (P.point l).form s.Ω s.Ω := by
    change ⟪s.Ω,Chart.spacetime.smear g q.positive (P.point l)
      (hookTests.schwartz f) s.Ω⟫_ℂ = _
    rw [Chart.weak]
    simp only [hx,reg,integral_mul_const]
    rfl
  rw [h,scalarTest,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
    inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,s.unit] at eq
  rw [sub_eq_iff_eq_add.mp eq]
  push_cast
  ring

theorem packet_center (a : Packet) (h : ∀ f : hookTests.compact,
    (P.read g q.positive hookTests l f).act = scalarTest M encode (scalar_vacuum M encode a) f) :
    (P.point l).form s.Ω s.Ω = 0 := by
  have eq := scalar_average h ⟨_,a.valid hookTests 0⟩
  change scalar_vacuum M encode a = _ * (∫ x, (hookTests.val (a.probe hookTests 0) x : ℂ)) at eq
  rw [packet_mass,mul_one] at eq
  exact add_right_cancel (eq.symm.trans (zero_add _).symm)

#print axioms XuGap.EnergyUnits.packet_mass
#print axioms XuGap.EnergyUnits.scalar_average
#print axioms XuGap.EnergyUnits.packet_center
end EnergyUnits
end XuGap
