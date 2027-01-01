import TargetMagneticSupport.Shift
import TargetMagneticSupport.Block
import TargetMagneticSupport.Flat

/-! Projecting to a single colour gives the original antiperiodic equation on at least one cycle. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
variable {N : ℕ+}

theorem no_flat_section (b : Lattice N) (v : Component N → ℂ)
    (e : ∀ i, periodicHopping (seamAt b) i *ᵥ v = v) : v = 0 := by
  funext ⟨x,s,a⟩
  obtain ⟨i,k⟩ := colour a
  let w : Component N → ℂ := fun p => v (p.1,p.2.1,a)
  have j : hopping b (trivialField N) i *ᵥ w = w := by
    funext ⟨y,t,d⟩
    have h' := congrFun (e i) (y,t,a)
    rw [forward] at h'
    rw [hop_trivial]
    simpa only [w,signAt,coeff,if_pos k] using h'
  exact congrFun (no_constant b i w j) (x,s,a)

theorem full_rank (N : ℕ+) :
    (periodicOverlap (fermionLinks (sample N))).det ≠ 0 := by
  rw [blocked]
  exact invertible _ (unitarity _) (commuting _) (no_flat_section _)

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.no_flat_section
#print axioms TargetMagneticSupport.full_rank
