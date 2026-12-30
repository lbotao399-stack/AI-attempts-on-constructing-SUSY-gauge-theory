import Regularity.LocalDensity

/-!
# Uniform conversion of pointwise magnetic margins to the unconditioned original quotient
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {s : Selection} {x y : CellSpace}

open XuGap.ActualFiniteSU2OverlapU01 (Config Site linkMeasure)
open XuGap.MagneticFock947
variable {n K : ℕ} [NeZero n] {B R δ c D : ℝ} {a b : Vec} {h k : C(UnitBox,ℝ)}

variable {p : PatchChoice} {A : Config n} {β : ℝ}

variable {S : MagneticScales} {M : ℕ} {ρ Q : ℝ} {u : Micro S} {f g : Vec → ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (r : Micro S) : NeZero r.side := ⟨(micro_side r).ne'⟩

def numerator (u : Micro S) (f g : Vec → ℝ) :=
  ∫ A, sourceDensity u (testAt u.side f) (testAt u.side g) A ∂linkMeasure u.side

def price (u : Micro S) (p : PatchChoice) (M : ℕ) (R : ℝ) :=
  sectorFloor M u.side u.β (chartPrice p.s) (twoFloor p u.side u.mass R) /
    (Real.exp u.β)^(6*u.side^4)

def certified (u : Micro S) (f g : Vec → ℝ) (P : ℝ) : Prop :=
  0 < (pfVacuum u).re ∧ (pfVacuum u).im = 0 ∧
  0 < (numerator u f g).re ∧ (numerator u f g).im = 0 ∧
  0 < P ∧ P ≤ (normalizedMass u f g).re ∧ (normalizedMass u f g).im = 0

theorem certify (e : Even u.side) (l : Continuous f) (r : Continuous g)
    (z : 0 < u.vac.integral) {P : ℝ} (t : 0 < P)
    (d : P ≤ (∫ A, localDensity u (asProfile l) (asProfile r) A ∂linkMeasure u.side) /
      u.vac.integral) : certified u f g P := by
  have a := t.trans_le d
  have h := (lt_div_iff₀ z).mp a
  rw [zero_mul] at h
  rw [certified,pfVacuum,(pf_integrable u e).2,numerator,evaluate_cells e,local_quotient e l r]
  simp only [Complex.ofReal_re,Complex.ofReal_im]
  rw [local_integral] at h
  exact ⟨z,trivial,h,trivial,t,d,trivial⟩

theorem local_sector (e : Even u.side) (l : Continuous f) (r : Continuous g)
    (d : ∀ x ∈ box, 0 ≤ f x) (v : ∀ x ∈ box, 0 ≤ g x)
    (m : 0 < M) (w : commonLower (asProfile l) (asProfile r) R)
    (q : fineAccurate p (asProfile l) (asProfile r) (R/2) M u.side) :
    certified u f g (price u p M R) := by
  have z := (raw_sector_margins (b:=u) (p:=p) m q.1).1
  have j := two_floor_pos p u.side (micro_mass u).2 w.1
  have b := sector_pos (n:=u.side) (β:=u.β) (C:=chartPrice p.s) m j
  apply certify e l r z (div_pos b (by positivity))
  apply le_trans (div_le_div_of_nonneg_left b.le z (vacuum_upper u))
  apply div_le_div_of_nonneg_right _ z.le
  have a := gaugeFloor_pos u.side u.β (chartPrice p.s+4*(M:ℝ)⁻¹*u.side)
  apply le_trans (mul_le_mul_of_nonneg_right (ball_volume m (reference p.s.ε u.side))
    (mul_nonneg a.le j.le))
  apply patch_integral _ _ _ _ (localDensity_integrable _ _ _)
    (localDensity_nonneg _ (fun x => d x x.property) (fun x => v x x.property))
  intro A c
  have t := gauge_margin u.nonneg q.1.2.1 (expanded_chart (reference_chart p.s _) c)
  obtain ⟨x,y,f₀⟩ := lines_exist p.s
  obtain ⟨scale₀,hy,F⟩ := (w.2 p.s).1
  have h : R < (continuumPair (asProfile l) (asProfile r) x y).re := by
    rw [F x y f₀,Complex.ofReal_re]
    linarith only [w.1,hy]
  rw [localDensity_eq]
  exact mul_le_mul t (ball_source m f₀ w.1 h q c (a.trans_le t).ne' u.mass)
    j.le (a.le.trans t)

#print axioms XuGap.MagneticGrid.Regularity.numerator
#print axioms XuGap.MagneticGrid.Regularity.price
#print axioms XuGap.MagneticGrid.Regularity.certified
#print axioms XuGap.MagneticGrid.Regularity.certify
#print axioms XuGap.MagneticGrid.Regularity.local_sector

end XuGap.MagneticGrid.Regularity
