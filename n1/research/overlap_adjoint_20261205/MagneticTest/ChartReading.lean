import ChartMass

/-!
# Microscopic readings of arbitrary nonnegative scalar probes, including rank loss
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
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

variable [NeZero n] {f g : MagCoord → ℝ}

def testAt (n : ℕ) (f : MagCoord → ℝ) (x : Site n) := f (unitSite x)

def pieceRead (U : Config n) (c : ℝ) (f g : MagCoord → ℝ) :=
  (barePair (plusKet n) (fineKet U) (testAt n f) (testAt n g) c).re

theorem piece_meas (n : ℕ) [NeZero n] (c : ℝ) (f g : MagCoord → ℝ) :
    Measurable (fun U : Config n => pieceRead U c f g) :=
  measurable_reading (fun v => (barePair (plusKet n) v (testAt n f) (testAt n g) c).re)
    (Complex.continuous_re.comp (continuous_marked _ _ _ _))

theorem piece_bounds (U : Config n) (c : ℝ) (a : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (b : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    0 ≤ pieceRead U c f g ∧ pieceRead U c f g ≤ c^2*(3*(n:ℝ)^4)^2 := by
  obtain ⟨_,p,e⟩ := plus_choice n
  obtain ⟨_,q,d⟩ := fine_choice U
  rw [pieceRead,e,d]
  have u (g : MagCoord → ℝ) (h : ∀ x, 0 ≤ g x ∧ g x ≤ 1) : unitTest (testAt n g) :=
    fun x => (abs_of_nonneg (h (unitSite x)).1).trans_le (h _).2
  exact ⟨(bare_positive p q (fun x => (a (unitSite x)).1) (fun x => (b (unitSite x)).1) c).1,
    (Complex.re_le_norm _).trans (bare_bound p q (u _ a) (u _ b) c)⟩

theorem piece_matches (U : Config n) (c : ℝ) (K : ℕ) :
    pieceRead U c (unitProbe K 0) (unitProbe K π) = doubleRead K c U := by
  have a (t : ℝ) : gridProbe n t K = testAt n (unitProbe K t) :=
    funext fun x => at_site x t K
  rw [doubleRead,a,a]
  rfl

def Micro.piece (b : Micro S) (f g : MagCoord → ℝ) (a : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h : ∀ x, 0 ≤ g x ∧ g x ≤ 1) : Column b :=
  ⟨fun U => pieceRead U b.mass f g,_,piece_meas _ _ _ _,fun U => piece_bounds U _ a h⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.piece_meas
#print axioms XuGap.MagneticGrid.piece_bounds
#print axioms XuGap.MagneticGrid.piece_matches
