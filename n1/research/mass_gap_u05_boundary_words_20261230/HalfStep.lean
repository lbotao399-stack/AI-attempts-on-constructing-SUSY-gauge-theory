import BoundaryWords.FieldPower

/-! A half-step translation costs one power of the spacing when applied as a test difference. The derivative index in the physical profile is shifted cyclically. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords ThermalWords
variable {tr : Trajectory} {μ : Fin 4} {i N k j d : ℕ}
variable {x v : E4} {φ ψ : Test} {r a : ℝ}
variable {γ : List (Fin 4)} {T : Finset (List (Fin 4))}

def axis (μ : Fin 4) := EuclideanSpace.single μ (1:ℝ)

theorem shift_argument (μ : Fin 4) (x : E4) (a : ℝ) :
    x - normal μ (-a/2) = x + (a/2) • axis μ := by
  ext ν
  simp only [PiLp.sub_apply,normal_apply,PiLp.add_apply,PiLp.smul_apply,axis,
    EuclideanSpace.single_apply,smul_eq_mul]
  by_cases e : μ = ν
  · subst ν
    simp
    ring
  · simp [e,Ne.symm e]

theorem along_axis (φ : Test) (γ : List (Fin 4)) (μ : Fin 4) (x : E4) (t : ℝ) :
    HasDerivAt (fun b : ℝ => profile γ φ (x + b • axis μ))
      (profile ((μ-1)::γ) φ (x + t • axis μ)) t := by
  have h : HasDerivAt (fun b : ℝ => x + b • axis μ) (axis μ) t := by
    simpa using (((hasDerivAt_id' t).smul_const (axis μ)).const_add x)
  have g : DifferentiableAt ℝ (profile γ φ) (x + t • axis μ) :=
    (profile γ φ).differentiableAt
  have q := (g.hasFDerivAt).comp_hasDerivAt t h
  change HasDerivAt _ (SchwartzMap.pderivCLM ℂ
    (EuclideanSpace.single (μ-1+1) (1:ℝ)) (profile γ φ) (x + t • axis μ)) _
  rw [SchwartzMap.pderivCLM_apply,sub_add_cancel]
  exact q

theorem step_bound (μ : Fin 4) (x : E4) (ha : 0 ≤ a)
    (h : ∀ y, ‖profile ((μ-1)::γ) φ y‖ ≤ r) :
    ‖profile γ φ (x - normal μ (-a/2)) - profile γ φ x‖ ≤ r * (a/2) := by
  have e := norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=a/2)
    (fun t _ => (along_axis φ γ μ x t).hasDerivWithinAt) (fun _ _ => h _)
    (a/2) ⟨by positivity,le_rfl⟩
  simpa only [shift_argument,zero_smul,add_zero,sub_zero] using e

#print axioms BoundaryWords.axis
#print axioms BoundaryWords.shift_argument
#print axioms BoundaryWords.along_axis
#print axioms BoundaryWords.step_bound

end BoundaryWords
end
