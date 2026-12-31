import SeaFour.Path

/-! Endpoint budgets for scalar factors used in the contractions. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
variable {t A B C D : ℝ} {f g : ℝ → ℂ}
variable {v : ℝ → ℝ}

theorem multiplier (z : ℂ) (h : ‖z‖ ≤ A) (t : ℝ) :
    PathBound t A 0 (fun _ => z) := by
  exact ⟨(norm_nonneg _).trans h,le_rfl,fun _ _ => h,fun _ _ _ _ _ => by simp [SeaChiral.length]⟩

theorem positive_path (ht : 0 ≤ t) (u : ∀ x ∈ Set.Icc 0 t, 0 ≤ v x)
    (h : MonotoneOn v (Set.Icc 0 t)) (k : v t ≤ A) :
    PathBound t A 1 (fun x => (v x:ℂ)) := by
  have b := u t ⟨ht,le_rfl⟩
  refine ⟨b.trans k,zero_le_one,?_,?_⟩
  · intro x hx
    rw [Complex.norm_real,Real.norm_of_nonneg (u x hx)]
    exact (h hx ⟨ht,le_rfl⟩ hx.2).trans k
  intro n q s w y
  apply (SeaChiral.telescope (t:=t) 0 1 _ v _ n q s w y).trans
  · rw [mul_one,one_mul]
    exact (sub_le_self _ (u 0 ⟨le_rfl,ht⟩)).trans k
  intro x z hx e hz
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg,mul_one]
  exact sub_nonneg.mpr (h ⟨hx,e.trans hz⟩ ⟨hx.trans e,hz⟩ e)

theorem negative_path (ht : 0 ≤ t) (u : ∀ x ∈ Set.Icc 0 t, 0 ≤ v x)
    (h : AntitoneOn v (Set.Icc 0 t)) (k : v 0 ≤ A) :
    PathBound t A 1 (fun x => (v x:ℂ)) := by
  have b := u 0 ⟨le_rfl,ht⟩
  refine ⟨b.trans k,zero_le_one,?_,?_⟩
  · intro x hx
    rw [Complex.norm_real,Real.norm_of_nonneg (u x hx)]
    exact (h ⟨le_rfl,ht⟩ hx hx.1).trans k
  intro n q s w y
  apply (SeaChiral.telescope (t:=t) 0 1 _ (fun x => -v x) _ n q s w y).trans
  · rw [mul_one,one_mul,neg_sub_neg]
    exact (sub_le_self _ (u t ⟨ht,le_rfl⟩)).trans k
  intro x z hx e hz
  rw [norm_sub_rev,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg,
    mul_one,neg_sub_neg]
  exact sub_nonneg.mpr (h ⟨hx,e.trans hz⟩ ⟨hx.trans e,hz⟩ e)

#print axioms XuGap.SeaFour.multiplier
#print axioms XuGap.SeaFour.positive_path
#print axioms XuGap.SeaFour.negative_path

end XuGap.SeaFour
