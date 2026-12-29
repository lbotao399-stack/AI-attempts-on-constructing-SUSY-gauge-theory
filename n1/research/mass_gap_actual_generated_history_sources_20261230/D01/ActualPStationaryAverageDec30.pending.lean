import XuGap.ActualStationaryHistoryRead948
import SampledBand

/-! Literal original spin-averaged A-fitted numerical rows evaluated on P.
The unaveraged P read need not have a real graph. The actual prescribed
average, not an invented post-fit change, is the input to SampledBand. -/
noncomputable section
namespace XuGap.ActualPStationaryAverageDec30
open scoped Matrix BigOperators
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeStationaryGraph
open XuGap.ActualStationaryGraphReality948
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualMagneticGraphProjector
open XuGap.ActualStationaryCountableNative948 XuGap.ActualStationaryHistoryRead948
variable {n:ℕ} [NeZero n] {Λ:Type*} {D:ℝ} {U:Config n}
variable {A B a C:ℝ}

def prescribedPPrice (a B C:ℝ) : ℝ := B*(C+4/(a/2)^2)

def prescribedPStationary
    (r : NativeRows n Λ A a (C*(n:ℝ)⁻¹^2) 1)
    (hAB:A≤B) (hB:0≤B) (ha:0<a) (hC:0≤C) (hsmall:C*(n:ℝ)⁻¹^2≤1) :
    Stationary (spinAverage r.raw) (prescribedPPrice a B C) := by
  obtain ⟨rw,cw⟩ := r.raw_bound ha (by positivity) hsmall le_rfl
  have hprice : A*(C*(n:ℝ)⁻¹^2+(1:ℝ)^2*Real.exp (-(a/2)*n)) ≤
      B*(C*(n:ℝ)⁻¹^2+(1:ℝ)^2*Real.exp (-(a/2)*n)) :=
    mul_le_mul_of_nonneg_right hAB (by positivity)
  have w := wind_square (n:=n) (a:=a/2) (by positivity)
  have b : B*(C*(n:ℝ)⁻¹^2+(1:ℝ)^2*Real.exp (-(a/2)*n)) ≤
      prescribedPPrice a B C*(n:ℝ)⁻¹^2 := by
    unfold prescribedPPrice
    simpa only [one_pow,one_mul] using
      (mul_le_mul_of_nonneg_left (add_le_add_left w (C*(n:ℝ)⁻¹^2)) hB).trans_eq (by ring)
  exact ⟨rootRate a,rootRate_nonneg ha,min_le_right _ _,
    by unfold prescribedPPrice; positivity,average_real _, 
    fun i => ((average_row (rootRate_nonneg ha) rw i).trans hprice).trans b,
    fun j => ((average_col (rootRate_nonneg ha) cw j).trans hprice).trans b⟩

def prescribedPBand
    (r : NativeRows n Λ A a (C*(n:ℝ)⁻¹^2) 1)
    (hAB:A≤B) (hB:0≤B) (ha:0<a) (hC:0≤C) (hsmall:C*(n:ℝ)⁻¹^2≤1)
    (k:ℕ) (p:0≤D) (h:loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t:nativeTime D (prescribedPPrice a B C) n) :
    Band U (totalPrice D (prescribedPPrice a B C)) :=
  sampledBand k p h t (prescribedPStationary r hAB hB ha hC hsmall)

theorem prescribedPBand_fields
    (r : NativeRows n Λ A a (C*(n:ℝ)⁻¹^2) 1)
    (hAB:A≤B) (hB:0≤B) (ha:0<a) (hC:0≤C) (hsmall:C*(n:ℝ)⁻¹^2≤1)
    (k:ℕ) (p:0≤D) (h:loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t:nativeTime D (prescribedPPrice a B C) n) :
    let b:=prescribedPBand r hAB hB ha hC hsmall k p h t
    b.H=sampledH k (seam U) ∧
      b.C₀=pullMatrix (graphC (occupiedNative k (seam U)) (spinAverage r.raw)) ∧
      b.width=k :=
  sampled_fields k p h t (prescribedPStationary r hAB hB ha hC hsmall)

#print axioms prescribedPStationary
#print axioms prescribedPBand_fields
end XuGap.ActualPStationaryAverageDec30
end
