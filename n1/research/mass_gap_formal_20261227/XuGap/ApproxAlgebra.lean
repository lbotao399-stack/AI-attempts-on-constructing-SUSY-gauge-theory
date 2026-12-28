import XuGap.SliceAlgebra

/-!
# Linear combinations and adjoints of local approximations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


variable {X} {e : GapScale} {D : ℝ → H →L[ℂ] H} {r R C : ℝ} {p : Bool} {m : ℕ}
variable {B : ℝ → H →L[ℂ] H} (d : FieldApprox X e r p D)

theorem FieldApprox.poly : SliceGrowth D d.k d.K :=
  ⟨(d.growth 0).nonneg,fun j => le_of_tendsto (d.limit j).norm
    (Eventually.of_forall fun n => (d.growth n).poly j)⟩

def FieldApprox.add (g : FieldApprox X e r p B) : FieldApprox X e r p (D + B) where
  A n := (d.A n).plus (g.A n)
  radius n := ⟨.add (d.radius n).1 (g.radius n).1,.add (d.radius n).2 (g.radius n).2⟩
  k := max d.k g.k
  K := d.K + g.K
  growth n := by rw [CoreField.corner_plus]; exact (d.growth n).add (g.growth n)
  limit j := by
    simp_rw [CoreField.corner_plus]
    exact (d.limit j).add (g.limit j)

def FieldApprox.scale (z : ℂ) : FieldApprox X e r p (z • D) where
  A n := (d.A n).scaled z
  radius n := ⟨.scale _ (d.radius n).1,.scale _ (d.radius n).2⟩
  k := d.k
  K := ‖z‖ * d.K
  growth n := by rw [CoreField.corner_scale]; exact (d.growth n).scale z
  limit j := by
    simp_rw [CoreField.corner_scale]
    exact (d.limit j).const_smul z

def FieldApprox.reverse : FieldApprox X e r p (adjointSlice D) where
  A n := (d.A n).reverse
  radius n := ⟨(d.radius n).2,(d.radius n).1⟩
  k := d.k
  K := d.K
  growth n := by rw [← CoreField.corner_star]; exact (d.growth n).star
  limit j := by
    simp_rw [← CoreField.corner_star]
    exact (ContinuousLinearMap.adjoint.continuous.tendsto _).comp (d.limit j)

def FieldApprox.unit (X : ContinuumSector S L ι) (e : GapScale) (r : ℝ) :
    FieldApprox X e r false (S.unitSlice e) where
  A _ := S.coreUnit
  radius _ := ⟨.unit,.unit⟩
  k := 0
  K := 1
  growth _ := by rw [S.corner_unit]; exact S.unit_growth _
  limit _ := by simp_rw [S.corner_unit]; exact tendsto_const_nhds

def FieldApprox.zero (X : ContinuumSector S L ι) (e : GapScale) (r : ℝ) (p : Bool) :
    FieldApprox X e r p 0 where
  A _ := ⟨0,0,fun _ _ => by simp⟩
  radius _ := ⟨.zero _,.zero _⟩
  k := 0
  K := 0
  growth _ := by
    refine ⟨le_rfl,fun j => ?_⟩
    have he : (⟨0,0,fun _ _ => by simp⟩ : CoreField S.resolution.smooth).corner e
        (1+(j:ℝ)) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      exact map_zero (S.cut _)
    simp [he]
  limit _ := by
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    apply ContinuousLinearMap.ext
    intro v
    exact (map_zero (S.cut _)).symm

#print axioms XuGap.FieldApprox.poly

end XuGap
