import SeaTrim.Head

/-! The row coefficients and signed weights are frozen on each height profile throughout the deformation. -/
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
variable {d : ℕ} (r : FixedRegulator) (U : r.gaugeConfig)
variable {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable (H R : ι → Row r.geometry.n) (P : Selection r U I F d)

def coordinates (p : Profile U (2*d)) (j : Fin (2*d)) :=
  Classical.choose (P.fromFrame p j)

def deformed (z : ℂ) : Selection r U I (warp H R z) d where
  rows p j := synthesis I (warp H R z) (coordinates r U I F P p j)
  fromFrame p j := ⟨_,(Classical.choose_spec (P.fromFrame p j)).1,rfl⟩
  coeff := P.coeff
  unit := P.unit

def family (b : ℝ) (s : ℕ) (z : ℂ) :=
  totalK r U I (warp H R z) (deformed r U I F H R P z) b s

theorem at_one (e : ∀ i, F i = H i + R i) (b : ℝ) (s : ℕ) :
    family r U I F H R P b s 1 = totalK r U I F P b s := by
  have v (p : Profile U (2*d)) : (deformed r U I F H R P 1).rows p = P.rows p := by
    funext j
    change synthesis I (warp H R 1) _ = _
    rw [warp_one F H R e]
    exact (Classical.choose_spec (P.fromFrame p j)).2.symm
  funext m
  apply Finset.sum_congr rfl
  intro p _
  rw [pick,pick,v]
  rfl

theorem family_reverse {k : ℕ} {S : Submodule ℂ (Row r.geometry.n)}
    (h : holds I H U S) (w : Module.finrank ℂ S ≤ k) (b : ℝ) (s : ℕ) (m : ℝ) :
    ReverseAt k (fun z => family r U I F H R P b s z m) := by
  apply reverse_sum (u:=fun p z => pick r U I (warp H R z) (deformed r U I F H R P z) p m)
    (band r U b d s)
  intro p _
  by_cases a : gaugeDensity r.beta U = 0
  · simp only [pick,SeaSquare.atom,a,Complex.ofReal_zero,zero_mul,mul_zero]
    exact reverse_zero
  exact reverse_scale (reverse_scale
    (synth_reverse a I H R h w (coordinates r U I F P p) p m) _) (P.coeff p)

#print axioms XuGap.SeaTrim.coordinates
#print axioms XuGap.SeaTrim.deformed
#print axioms XuGap.SeaTrim.family
#print axioms XuGap.SeaTrim.at_one
#print axioms XuGap.SeaTrim.family_reverse

end XuGap.SeaTrim
