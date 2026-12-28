import OccupiedVolume
import Orientation

/-!
# Sign from the actual antiunitary and the ordered reading

The input frame is in ran H, the output columns are in plus.
The compression commutes with the frame pairing because the graph
transport commutes with charge conjugation. No determinant sign
or lower bound is imposed on the reading.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Submodule
open scoped ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 (Config)
variable {n K d : ℕ} [NeZero n] {U : Config n} {A : ℝ} {B : Band U A}

structure Ordered (T : Reading B d) where
  pairs : ℕ
  order : Lines pairs ≃ Fin d
  coordinate : ∀ i v, ⟪T.R (Pi.single i 1), T.R v⟫_ℂ = v i
  plus : ∀ i, T.R (Pi.single i 1) ∈ physicalPlus n
  left : ∀ i, T.L (Pi.single (order (i,1)) 1) =
    gridJ physicalJ (T.L (Pi.single (order (i,0)) 1))
  right : ∀ i, T.R (Pi.single (order (i,1)) 1) =
    gridJ physicalJ (T.R (Pi.single (order (i,0)) 1))

theorem reading_entry (T : Reading B d) (a : Ordered T) (i j : Fin d) :
    T.D i j = ⟪T.R (Pi.single i 1), onFields (B.H+B.C₀) (T.L (Pi.single j 1))⟫_ℂ := by
  have h := a.coordinate i (T.D *ᵥ Pi.single j 1)
  rw [T.read,← (physicalPlus n).inner_orthogonalProjection_left_eq_right,
    orthogonalProjection_eq_self_iff.mpr (a.plus i),Matrix.mulVec_single_one] at h
  exact h.symm

theorem reading_sign (T : Reading B d) (a : Ordered T) : T.D.det = (‖T.D.det‖:ℂ) := by
  refine ordered_sign T.D a.order ?_
  intro i j
  unfold paired
  simp only [submatrix_apply,reading_entry T a,a.left,a.right,B.transport,field_anti]
  refine ⟨?_,True.intro⟩
  rw [← field_anti,field_square,inner_neg_right,neg_neg]

theorem ordered_volume (s : Selection) (g : ready s A n K)
    (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    {c : ℝ} (hc : 0 < c) (small : 192*c ≤ s.ε)
    (T : Reading B d) (a : Ordered T) :
    measuredPair (missing B.F) physicalJ K ∧ T.D.det = (T.D.det.re:ℂ) ∧
      (c/(n:ℝ)) ^ (6*n^4-4) ≤ T.D.det.re := by
  obtain ⟨_,_,p,low⟩ := band_volume B s g q hc small T
  rw [reading_sign T a,Complex.ofReal_re]
  exact ⟨p,rfl,low⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.reading_entry
#print axioms XuGap.MagneticGrid.reading_sign
#print axioms XuGap.MagneticGrid.ordered_volume
