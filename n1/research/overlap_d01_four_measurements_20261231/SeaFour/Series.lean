import SeaFour.Schedule

/-! A common path test can be applied after finite summation. -/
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
variable {t A B C : ℝ} {f g : ℝ → ℂ}

theorem extend_path (h : PathBound t A C f) (e : ∀ m ∈ Set.Icc 0 t, f m = g m) :
    PathBound t A C g := by
  refine ⟨h.nn,h.cost,fun m v => (e m v) ▸ h.size _ v,?_⟩
  intro n q ord a b
  have d (i : ℕ) (k : i ≤ n) : f (q i) = g (q i) :=
    e (q i) ⟨a.trans (ord (Nat.zero_le i)),(ord k).trans b⟩
  apply le_trans _ (h.walk n q ord a b)
  exact le_of_eq (Finset.sum_congr rfl fun i hi => by
    have k := Finset.mem_range.mp hi
    rw [d i k.le,d (i+1) k])

theorem signed_path (h : PathBound t A C f) (k : PathBound t B C g) :
    PathBound t (A+B) C (fun m => f m - g m) := by
  have e := prod_path (multiplier (-1) (show ‖(-1:ℂ)‖ ≤ 1 by simp) t) k
  rw [one_mul,zero_add] at e
  simpa only [sub_eq_add_neg,neg_one_mul] using sum_path h e le_rfl le_rfl

theorem series {ι : Type*} (S : Finset ι) (v : ι → ℝ → ℂ) (a : ι → ℝ) (c : 0 ≤ C)
    (h : ∀ i ∈ S, PathBound t (a i) C (v i)) :
    PathBound t (∑ i ∈ S, a i) C (fun m => ∑ i ∈ S, v i m) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨le_rfl,c,fun _ _ => by simp, fun _ _ _ _ _ => by simp [SeaChiral.length]⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact sum_path (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) le_rfl le_rfl

#print axioms XuGap.SeaFour.extend_path
#print axioms XuGap.SeaFour.signed_path
#print axioms XuGap.SeaFour.series

end XuGap.SeaFour
