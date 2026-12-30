import WilsonPatch.SectorShare

/-!
# Variation of an arbitrary bounded complex reading against the same positive probe weight
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {b : Micro S} {n M : ℕ} [NeZero n] {p : PatchChoice} {K D B β r t : ℝ}
open Real (exp log)



open XuGap.MagneticMixedDerivatives947 (MagCoord)
open XuGap.MagneticFock947
variable {f g : MagCoord → ℝ} {s : Set (Config b.side)}

theorem tilt_cap {z : Column b} (a : budget K z)
    (f : Column b) (q : f.scale ≤ z.scale) (m : MeasurableSet s)
    (r : 0 ≤ β) (y : ∀ A ∈ s, (β-b.β)*action A ≤ t)
    (j : t + log (polarGain β b.side) + loss K b.side ≤ D) :
    (∫ A in s, f.density A ∂linkMeasure b.side) ≤ exp D * z.integral := by
  let g := polarGain β b.side
  have v : 0 < g := polar_pos _ _
  have u : exp t * g ≤ exp D * exp (-loss K b.side) := by
    calc
      exp t * g = exp (t + log g) := by rw [Real.exp_add,Real.exp_log v]
      _ ≤ exp (D + -loss K b.side) := Real.exp_le_exp.mpr (by dsimp [g];linarith only [j])
      _ = _ := Real.exp_add _ _
  refine (tilt_price f r m y).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a.2 (Real.exp_pos _).le)
  have e := mul_le_mul_of_nonneg_left u (baseline_pos b.β b.side).le
  have k := (f.bound 1).1.trans (f.bound 1).2
  have c := mul_le_mul e q k (mul_nonneg (baseline_pos _ _).le
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  exact c.trans_eq (by ring)

theorem dominated_cold {z : Column b} (a : budget K z)
    (f : Column b) (q : f.scale ≤ z.scale) (p : 2 ≤ b.side)
    (m : MeasurableSet s) (h : ∀ A ∈ s, action A ≤ thresholdEnergy K b.side) :
    (∫ A in s, f.density A ∂linkMeasure b.side) ≤ exp (-2*(b.side:ℝ)^4) * z.integral := by
  have t : 0 < newTilt K b.side := Real.exp_pos _
  refine tilt_cap a f q m t.le ?_ (cold_saving_two p K)
  exact fun A e => (mul_le_mul_of_nonneg_right (sub_le_self _ b.nonneg) (action_nonneg A)).trans
      ((mul_le_mul_of_nonneg_left (h A e) t.le).trans_eq (tilt_product K _))

theorem dominated_tilt {z : Column b} (a : budget K z)
    (f : Column b) (q : f.scale ≤ z.scale) (p : 2 ≤ b.side)
    (m : MeasurableSet s) (h : ∀ A ∈ s, action A ≤ thresholdEnergy K b.side) :
    (∫ A in s, f.density A ∂linkMeasure b.side) ≤ exp (-(b.side:ℝ)^4) * z.integral := by
  refine (dominated_cold a f q p m h).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ?_) a.positive.le)
  linarith only [pow_nonneg (Nat.cast_nonneg (α:=ℝ) b.side) 4]

def absoluteColumn (b : Micro S) (f g : Site b.side → ℝ)
    (i : unitTest f) (j : unitTest g) : Column b where
  test U := ‖barePair (plusKet b.side) (fineKet U) f g b.mass‖
  scale := b.mass^2 * (3*(b.side:ℝ)^4)^2
  meas := measurable_reading (fun v => ‖barePair (plusKet b.side) v f g b.mass‖)
    (continuous_marked _ _ _ _).norm
  bound U := by
    obtain ⟨_,l,e⟩ := plus_choice b.side
    obtain ⟨_,k,d⟩ := fine_choice U
    rw [e,d]
    exact ⟨norm_nonneg _,bare_bound l k i j b.mass⟩

theorem absolute_density (e : Even b.side) {i j : Site b.side → ℝ}
    (x : unitTest i) (y : unitTest j) (U : Config b.side) :
    ‖sourceDensity b i j U‖ = (absoluteColumn b i j x y).density U := by
  rw [source_density b e,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (gauge_positive _ _)]
  rfl

#print axioms XuGap.MagneticGrid.WilsonPatch.tilt_cap
#print axioms XuGap.MagneticGrid.WilsonPatch.dominated_cold
#print axioms XuGap.MagneticGrid.WilsonPatch.dominated_tilt
#print axioms XuGap.MagneticGrid.WilsonPatch.absoluteColumn
#print axioms XuGap.MagneticGrid.WilsonPatch.absolute_density

end XuGap.MagneticGrid.WilsonPatch
