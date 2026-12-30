import Recovered.Subsets
import SphereChord

/-! Left translation takes the magnetic collar into the flat collar at the same Haar law. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Config Op SU2 Link fundamental linkMeasure gaugeHaar)
variable {n m : ℕ} {A V : Config n}
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
open scoped Matrix.L2OpNorm
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales}
def move (A : Config n) := MeasurableEquiv.mulLeft A⁻¹

theorem move_law (A : Config n) :
    MeasurePreserving (move A) (linkMeasure n) (linkMeasure n) := by
  exact measurePreserving_pi (fun _ : Link n => gaugeHaar) (fun _ => gaugeHaar)
    (f:=fun i u => (A i)⁻¹ * u) (fun i => measurePreserving_mul_left gaugeHaar (A i)⁻¹)

theorem move_patch {r : ℝ} (h : V ∈ patch A r) :
    move A V ∈ patch (1 : Config n) r := by
  rw [patch_mem] at h ⊢
  intro i
  change ‖fundamental ((A i)⁻¹ * V i) - fundamental (1 : SU2)‖ < r
  have e := chord_left (A i)⁻¹ (V i) (A i)
  rw [inv_mul_cancel] at e
  rw [e]
  exact h i

def flatMove (p : PatchChoice) (S : MagneticScales) :=
  move (reference p.s.ε S.n)

theorem flat_law (p : PatchChoice) (S : MagneticScales) :
    MeasurePreserving (flatMove p S) (linkMeasure S.n) (linkMeasure S.n) := move_law (reference p.s.ε S.n)

theorem flat_move {U : Config S.n} (q : U ∈ region p S) : flatMove p S U ∈ ball S := by
  have e := move_patch (A:=reference p.s.ε S.n) (r:=(S.n:ℝ)⁻¹^4) (V:=U) q
  rw [ball,patch_mem]
  intro i
  apply lt_of_lt_of_le ((patch_mem _ _ _).mp e i)
  have h : 1 ≤ (S.n:ℝ) := by exact_mod_cast S.hn
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ h) (by norm_num)

#print axioms XuGap.MagneticGrid.Recovered.move
#print axioms XuGap.MagneticGrid.Recovered.move_law
#print axioms XuGap.MagneticGrid.Recovered.move_patch
#print axioms XuGap.MagneticGrid.Recovered.flatMove
#print axioms XuGap.MagneticGrid.Recovered.flat_law
#print axioms XuGap.MagneticGrid.Recovered.flat_move

end XuGap.MagneticGrid.Recovered
end
