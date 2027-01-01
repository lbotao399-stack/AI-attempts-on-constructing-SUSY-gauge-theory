import TargetStressTransfer.Compression

/-! Differentiate the backwards translated vectors on a finite band. The sign is fixed by the time and space conventions for GoT.PoincareRep.P. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate ContDiff
def axis (μ : Fin 4) : E4 := EuclideanSpace.single μ 1

def phase (μ : Fin 4) : ℂ := if μ = 0 then Complex.I else - Complex.I

theorem phase_norm (μ : Fin 4) : ‖phase μ‖ = 1 := by unfold phase; split <;> simp

theorem phase_conj (μ : Fin 4) : conj (phase μ) = -phase μ := by
  unfold phase
  split <;> simp

theorem velocity (sp : U.SpectrumIn forwardCone) {F : ℝ} (μ : Fin 4)
    (v : U.smooth) (hv : (v : H) ∈ U.low F) :
    (U.gen (axis μ) v : H) = phase μ • momentum U F μ v := by
  rw [← on_low U sp μ v hv]
  change (U.gen (axis μ) v : H) =
    phase μ • ((if μ = 0 then -Complex.I else Complex.I) • (U.gen (axis μ) v : H))
  rw [smul_smul]
  have z : phase μ * (if μ = 0 then -Complex.I else Complex.I) = 1 := by
    unfold phase
    split <;> simp
  rw [z,one_smul]

theorem backwards (sp : U.SpectrumIn forwardCone) {F : ℝ} {v : H} (hv : v ∈ U.low F)
    (μ : Fin 4) (x : E4) :
    HasDerivAt (fun t : ℝ => U.trans (-(x + t • axis μ)) v)
      ((-phase μ) • momentum U F μ (U.trans (-x) v)) 0 := by
  have m := translated_low U hv (-x)
  let w : U.smooth := ⟨U.trans (-x) v, smooth_low U sp m⟩
  have sm : DifferentiableAt ℝ (fun y => U.trans y (w : H)) 0 :=
    (ContDiff.differentiable (show ContDiff ℝ ∞ (fun y => U.trans y (w : H)) from w.2)
      (by simp)) _
  have d : HasDerivAt (fun t : ℝ => -(t • axis μ)) (-(axis μ)) 0 := by
    have z : HasDerivAt (fun t : ℝ => t • axis μ) (axis μ) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const (axis μ)
    exact z.neg
  have y := (show HasFDerivAt (fun z => U.trans z (w : H))
    (fderiv ℝ (fun z => U.trans z (w : H)) 0) (-((0:ℝ) • axis μ)) from by
      simpa using sm.hasFDerivAt).comp_hasDerivAt (0:ℝ) d
  rw [map_neg,show fderiv ℝ (fun z => U.trans z (w : H)) 0 (axis μ) =
      phase μ • momentum U F μ w from velocity U sp μ w m] at y
  have eq : (fun t : ℝ => U.trans (-(x+t • axis μ)) v) =
      (fun z => U.trans z (w : H)) ∘ (fun t : ℝ => -(t • axis μ)) := by
    funext t
    rw [neg_add_rev, U.trans_add]
    rfl
  rw [eq, neg_smul]
  exact y

end
end TargetStressTransfer

#print axioms TargetStressTransfer.axis
#print axioms TargetStressTransfer.phase
#print axioms TargetStressTransfer.phase_norm
#print axioms TargetStressTransfer.phase_conj
#print axioms TargetStressTransfer.velocity
#print axioms TargetStressTransfer.backwards
