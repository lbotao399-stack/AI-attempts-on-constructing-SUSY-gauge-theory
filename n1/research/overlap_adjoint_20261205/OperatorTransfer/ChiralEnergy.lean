import FarCut

/-!
# Energy images in the joint kernel of the dotted charges

Only finite energy cuts are used to close the kernel condition.
No inverse of the Hamiltonian is needed.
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
variable {g : Generators m} {φ : Grading s} (q : Charges g φ)
    {x y : D} {a b : H} {A B : Ops D}


def chiralCore (q : Charges g φ) : Submodule ℂ D :=
  ⨅ i, LinearMap.ker (q.physical.bar i)

def chiralEnergy (q : Charges g φ) : Submodule ℂ H :=
  ((chiralCore q).map (D.subtype.comp s.energy)).topologicalClosure

theorem chiral_iff : x ∈ chiralCore q ↔ ∀ i, q.physical.bar i x = 0 := by
  simp [chiralCore,Submodule.mem_iInf,LinearMap.mem_ker]

theorem chiral_energy (h : x ∈ chiralCore q) : s.energy x ∈ chiralCore q := by
  rw [chiral_iff] at h ⊢
  intro i
  rw [← q.time,← Module.End.mul_apply,← (q.physical.commBar 0 i).eq,
    Module.End.mul_apply,h i,map_zero]

theorem energy_member (h : x ∈ chiralCore q) : (s.energy x : H) ∈ chiralEnergy q :=
  Submodule.le_topologicalClosure _ ⟨x,h,rfl⟩

theorem chiral_cut (he : 0 ≤ e) (h : x ∈ chiralCore q) (i : Fin 2) :
    q.physical.cutBar q.cut he i x = 0 := by
  apply ext_inner_left ℂ
  intro y
  rw [← q.physical.cut_adjoint q.cut he,ContinuousLinearMap.adjoint_inner_right]
  change ⟪q.physical.Q i (q.cut.core he y),x⟫_ℂ = _
  rw [q.physical.adj,(chiral_iff q).mp h i,inner_zero_right,inner_zero_right]

theorem chiral_limit (ha : a ∈ chiralEnergy q) (he : 0 ≤ e) :
    s.cut.core he a ∈ chiralCore q := by
  rw [chiral_iff]
  intro i
  apply Subtype.ext
  change q.physical.cutBar q.cut he i a = 0
  apply closure_minimal (s := ((chiralCore q).map (D.subtype.comp s.energy) : Set H))
    (t := {y : H | q.physical.cutBar q.cut he i y = 0})
    _ (isClosed_eq (q.physical.cutBar q.cut he i).continuous continuous_const) ha
  rintro _ ⟨z,hz,rfl⟩
  exact chiral_cut q he (chiral_energy q hz) i

include q in
theorem energy_zero (h : ⟪x,s.energy x⟫_ℂ = 0) : s.energy x = 0 := by
  rw [← q.time] at h ⊢
  have z (i : Fin 2) : q.physical.Q i x = 0 ∧ q.physical.bar i x = 0 := by
    have hi := q.physical.component x i
    rw [h,Complex.zero_re,mul_zero] at hi
    constructor <;> apply norm_eq_zero.mp <;> nlinarith
      [sq_nonneg ‖q.physical.Q i x‖,sq_nonneg ‖q.physical.bar i x‖]
  apply (smul_eq_zero.mp (show (4:ℂ) • q.physical.P 0 x = 0 from ?_)).resolve_left (by norm_num)
  rw [← LinearMap.smul_apply,← q.physical.trace,LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,
      (z i).1,(z i).2,map_zero,map_zero,add_zero]

#print axioms XuGap.EnergyUnits.chiral_iff
#print axioms XuGap.EnergyUnits.chiral_energy
#print axioms XuGap.EnergyUnits.energy_member
#print axioms XuGap.EnergyUnits.chiral_cut
#print axioms XuGap.EnergyUnits.chiral_limit
#print axioms XuGap.EnergyUnits.energy_zero
end EnergyUnits
end XuGap
