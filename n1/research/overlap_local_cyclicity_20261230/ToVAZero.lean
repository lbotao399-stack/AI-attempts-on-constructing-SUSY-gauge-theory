import ToVAHeat
import ToVATime
import ToVField
import FdTruncate

/-! The distributional real-time formula forces the sharp-time off-diagonal block to vanish. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory GoT.Point ChiralValues InsertionEstimate FieldReconstruction EuclideanTotal
namespace SharpCyclic
variable {T : Theory} {I : Type} {E : I → T.U.smooth} {A : MatrixForm T} {F : OperatorField T}

theorem compact_zero (vac : ∀ x, T.U.trans x T.Ω = T.Ω) (q : TraceZero A)
    (b : SharpBound A) (plane : PlaneField E A F) (Z : T.L) (f : Test)
    (hf : HasCompactSupport f) (v w : T.U.smooth)
    (hv : (v : T.H) ∈ hull (withField T F)) (hw : (w : T.H) ∈ (hull (withField T F))ᗮ) :
    A Z f v w = 0 := by
  obtain ⟨N,m,r⟩ := b Z
  have e : realSlice A Z f v w 0 = 0 := by
    apply separate _ (plane.1 Z f v w).1 (slice_continuous q r f v w)
    intro χ d _
    obtain ⟨g,hg,c⟩ := time_test f hf χ d
    simp_rw [← time_slice q Z f g v w χ c]
    rw [← (plane.1 Z g v w).2]
    exact Submodule.inner_left_of_mem_orthogonal
      (field_mem (translates vac plane) plane.2.1 Z g hg hv) hw
  simpa only [realSlice,clock,zero_smul,neg_zero,moved_zero,Deriv.tr_zero] using e

theorem trace_zero : TraceClaim := by
  intro T I E A F vac q b plane Z f v w hv hw
  obtain ⟨N,m,r⟩ := b Z
  obtain ⟨C,P,d⟩ := profile_est r v w
  obtain ⟨u,p,c⟩ := FieldReconstruction.compact f
  have h := ((continuous_sup P).tendsto 0 |>.comp
    (show Tendsto (fun n => f - u n) atTop (𝓝 0) from by
      simpa only [sub_self] using (tendsto_const_nhds (x := f)).sub p)).const_mul C
  rw [map_zero,mul_zero] at h
  have s (n : ℕ) : ‖A Z f v w‖ ≤ C * sn P (f - u n) := by
    have a := d (f - u n)
    rw [map_sub] at a
    change ‖A Z f v w - A Z (u n) v w‖ ≤ _ at a
    rw [compact_zero vac q b plane Z _ (c n).1 v w hv hw,sub_zero] at a
    exact a
  exact norm_le_zero_iff.mp (ge_of_tendsto' h s)

#print axioms SharpCyclic.compact_zero
#print axioms SharpCyclic.trace_zero
end SharpCyclic
