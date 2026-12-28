import XuGap.TupleLaw
import XuGap.EquationVector

/-!
# Local gauge rotations in the literal matrix regulator
-/

noncomputable section
open Matrix
open scoped Kronecker
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n]

def tupleRotation (g : BoxSite n → GaugeSU) (x : Site n) : SU2 :=
  matrixLink (g (tupleSite n x))

theorem tupleRotation_onto (G : Site n → SU2) :
    ∃ g : BoxSite n → GaugeSU, tupleRotation g = G := by
  choose h hh using fun x => matrixLink_bijective.2 (G x)
  refine ⟨fun x => h ((tupleSite n).symm x),?_⟩
  funext x
  simp only [tupleRotation,Equiv.symm_apply_apply,hh]

def originalChange (G : Site n → SU2) (V : Config n) : Config n :=
  fun e => G e.1 * V e * (G (advance e.1 e.2))⁻¹

omit [NeZero n] in
def originalRotation (G : Site n → SU2) : Op n :=
  fun i j => if i.1 = j.1 ∧ i.2.1 = j.2.1 then
    (ActualFiniteSU2OverlapU01.adjColor (G i.1) i.2.2 j.2.2 : ℂ) else 0

theorem originalChange_tuple (g : BoxSite n → GaugeSU) (U : BoxGauge n) :
    originalChange (tupleRotation g) (tupleConfig n U) = tupleConfig n (gaugeChange g U) := by
  funext ⟨x,i⟩
  simp only [originalChange,tupleConfig_apply,gaugeChange,tupleRotation,tupleSite_step,map_mul,
    matrixLink_inv]

theorem originalRotation_tuple (g : BoxSite n → GaugeSU) :
    originalRotation (tupleRotation g) = tupleOp n (fullGauge g) := by
  ext a b
  obtain ⟨⟨s,x,c⟩,rfl⟩ := (tupleSlot n).surjective a
  obtain ⟨⟨t,y,d⟩,rfl⟩ := (tupleSlot n).surjective b
  rw [tupleOp_apply,tupleSlot_apply,tupleSlot_apply]
  simp only [originalRotation,tupleRotation,Equiv.apply_eq_iff_eq,Equiv.apply_symm_apply,tuple_color,
    colorFlip_twice,fullGauge,kronecker_apply,Matrix.one_apply,colorGauge,edgeMatrix,of_apply,id_eq]
  by_cases h : x = y <;> by_cases e : s = t <;> simp [h,e]

theorem originalRotation_det (G : Site n → SU2) : (originalRotation G).det = 1 := by
  obtain ⟨g,rfl⟩ := tupleRotation_onto G
  rw [originalRotation_tuple,tupleOp,det_reindexAlgEquiv,fullGauge_det]

theorem originalRotation_orthogonal (G : Site n → SU2) :
    (originalRotation G)ᵀ * originalRotation G = 1 := by
  obtain ⟨g,rfl⟩ := tupleRotation_onto G
  rw [originalRotation_tuple,tupleOp_transpose,← map_mul,fullGauge_transpose,
    unitary.star_mul_self_of_mem (fullGauge_unitary g),map_one]

theorem originalChange_density (G : Site n → SU2) (β : ℝ) (V : Config n) :
    ActualFiniteSU2OverlapU01.gaugeDensity β (originalChange G V) =
      ActualFiniteSU2OverlapU01.gaugeDensity β V := by
  obtain ⟨g,rfl⟩ := tupleRotation_onto G
  obtain ⟨U,rfl⟩ := (tupleConfig_bijective n).2 V
  rw [originalChange_tuple,tupleConfig_density,tupleConfig_density,gaugeDensity_gauge]

theorem originalChange_majorana (G : Site n → SU2) (V : Config n) {β : ℝ}
    (h : ActualFiniteSU2OverlapU01.gaugeDensity β V ≠ 0) (m : ℝ) :
    (originalRotation G)ᵀ * ActualFiniteSU2OverlapU01.majoranaMatrix (originalChange G V) m *
      originalRotation G = ActualFiniteSU2OverlapU01.majoranaMatrix V m := by
  obtain ⟨g,rfl⟩ := tupleRotation_onto G
  obtain ⟨U,rfl⟩ := (tupleConfig_bijective n).2 V
  rw [tupleConfig_density] at h
  have he : XuGap.gaugeDensity β (gaugeChange g U) ≠ 0 := by rwa [gaugeDensity_gauge]
  rw [originalRotation_tuple,originalChange_tuple,tupleOp_transpose,tupleConfig_majorana _ h,
    tupleConfig_majorana _ he,← map_mul,← map_mul,majoranaMatrix_gauge]

end XuGap

#print axioms XuGap.tupleRotation_onto
#print axioms XuGap.originalChange_tuple
#print axioms XuGap.originalRotation_tuple
#print axioms XuGap.originalRotation_det
#print axioms XuGap.originalRotation_orthogonal
#print axioms XuGap.originalChange_density
#print axioms XuGap.originalChange_majorana
