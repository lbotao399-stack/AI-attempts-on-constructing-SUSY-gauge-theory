import WordMixed

/-!
# The unsquared minor sees only the four particle components
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable [NeZero n] {U : Config n} {B D : ℝ} {s : Selection} {K : ℕ}
variable {d : Band U B} {T : BandSlope d}
open Matrix
variable {m : ℕ} {Z : Reading d m}

variable {u v w t : Fields n}
theorem marked_mixed_four (o : Ordered Z) (T : BandSlope d)
    (p : u ∈ missing d.F) (a : v ∈ missing d.F) (b : w ∈ missing d.F) (c : t ∈ missing d.F)
    (x y z r : Source n) :
    markedEntry Z [u,v,w,t] [x,y,z,r] = Z.D.det *
      fourMinors (particle d u) (particle d v) (particle d w) (particle d t)
        (topSlot x) (topSlot y) (topSlot z) (topSlot r) := by
  have e : ∀ h ∈ [u,v,w,t], h ∈ physicalPlus n := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl|rfl|rfl)
    · exact p.2
    · exact a.2
    · exact b.2
    · exact c.2
  rw [marked_factor o T _ e]
  by_cases z₀ : Z.D.det = 0
  · rw [z₀,zero_mul,zero_mul]
  have k := empty_column (missing d.F) (columns Z.R) (right_clear z₀)
  change Z.D.det * ⟪filled (columns Z.R),strip [u,v,w,t]
    (finalLetter T x (finalLetter T y
      (finalLetter T z (finalLetter T r (filled (columns Z.R))))))⟫_ℂ = _
  rw [strip_mixed_four (k _ p) (k _ a) (k _ b) (k _ c),birth_minors T p a b c,inner_smul_right,
    inner_self_eq_norm_sq_to_K,right_filled o]
  simp

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.marked_mixed_four
