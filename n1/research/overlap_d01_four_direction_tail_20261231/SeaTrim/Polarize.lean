import SeaTrim.Reverse

/-! Expand the original undivided ordered word before using any inverse covariance. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTrim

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
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
open SeaSquare
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)

def heads (a : Fin k → Bool) := Finset.univ.filter (fun i => a i = true)

def blend (h u : Fin k → Row n) (a : Fin k → Bool) (i : Fin k) : Row n :=
  if a i then h i else u i

theorem word_scale (v : Fin k → Row n) (b : Fin k → ℂ) :
    fieldWord U x k (fun i => b i • v i) = (∏ i, b i) * fieldWord U x k v := by
  simp_rw [← field_read]
  let B := ExteriorAlgebra.ιMulti ℂ (M:=Row n) k
  change fieldKet U x (B.toMultilinearMap (fun i => b i • v i)) = _
  rw [MultilinearMap.map_smul_univ,map_smul]
  rfl

theorem word_split (h u : Fin k → Row n) (z : ℂ) :
    fieldWord U x k (fun i => z • h i + u i) =
      ∑ a : Fin k → Bool, z ^ (heads a).card * fieldWord U x k (blend h u a) := by
  let v (i : Fin k) (q : Bool) := if q then z • h i else u i
  have main := word_sum (U:=U) (x:=x) v (fun _ => Finset.univ)
  simp only [Fintype.sum_bool,Fintype.piFinset_univ,v,ite_true,Bool.false_eq_true,ite_false] at main
  rw [main]
  apply Finset.sum_congr rfl
  intro a _
  let b (i : Fin k) := if a i then z else 1
  have hb : (∏ i, b i) = z ^ (heads a).card := by
    simp only [b,heads,Finset.prod_filter,← Finset.prod_const]
  rw [← hb,← word_scale]
  congr 1
  funext i
  cases e : a i <;> simp [blend,b,e]

def imageRow (c : Colour U) : Row n →ₗ[ℂ] Row n :=
  (heightProjection U c).vecMulLinear.comp (splitRoot U).vecMulLinear

theorem packet_split (h u : Fin (2*d) → Row n) (p : Profile U (2*d)) (z : ℂ) :
    packet (fun i => z • h i + u i) p x =
      ∑ a : Fin (2*d) → Bool, z ^ (heads a).card * packet (blend h u a) p x := by
  change fieldWord U x _ (fun i => imageRow (p i) (z • h i + u i)) = _
  simp_rw [map_add,map_smul]
  rw [word_split (fun i => imageRow (p i) (h i)) (fun i => imageRow (p i) (u i))]
  refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_
  unfold SeaSquare.packet SeaRoster.slice
  congr 1
  funext i
  cases e : a i <;> simp [blend,e] <;> rfl

#print axioms XuGap.SeaTrim.heads
#print axioms XuGap.SeaTrim.blend
#print axioms XuGap.SeaTrim.word_scale
#print axioms XuGap.SeaTrim.word_split
#print axioms XuGap.SeaTrim.imageRow
#print axioms XuGap.SeaTrim.packet_split

end XuGap.SeaTrim
