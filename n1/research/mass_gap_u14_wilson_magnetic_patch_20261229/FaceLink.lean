import WilsonPatch.SingleLink

/-!
# The free pivot remains Haar for either orientation at a twisted face
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped BigOperators
set_option maxHeartbeats 425000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset MeasureTheory Filter
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure gaugeHaar)
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config SU2 coord advance)
open XuGap.ActualMicroscopicRowsU01 (retreat retreat_advance)
open XuGap.ActualU1WilsonFrameU01 (advance_retreat advance_coord_other)
variable {n : ℕ} [NeZero n]

abbrev Twist (n : ℕ) := Face n → SU2 × SU2

def route (w : Twist n) (f : Face n) (A : Config n) : SU2 :=
  A (east f) * ((w f).1 * A (north f) * (w f).1⁻¹) *
    ((w f).2 * A (west f) * (w f).2⁻¹)⁻¹ * (A (south f))⁻¹

theorem route_cont (w : Twist n) (f : Face n) : Continuous (route w f) := by
  unfold route
  have a (r : Link n) : Continuous (fun A : Config n => A r) := continuous_apply _
  have c (u : SU2) : Continuous (fun _ : Config n => u) := continuous_const
  exact (((a (east f)).mul
    (((c (w f).1).mul (a (north f))).mul (c (w f).1⁻¹))).mul
    (((c (w f).2).mul (a (west f))).mul (c (w f).2⁻¹)).inv).mul (a (south f)).inv

theorem average_pivot (w : Twist n) {φ : SU2 → ℝ} (c : Continuous φ)
    (A : Config n) {p : Link n} (a : p ∈ pivots n) :
    (∫ u, φ (route w (picked p) (oneEdge p u * A)) ∂gaugeHaar) = ∫ u, φ u ∂gaugeHaar := by
  have v := top p a
  have e := distinct a v.base₁
  have s := distinct a v.base₂
  let f := picked p
  let x := (w f).1
  let y := (w f).2
  rcases v.far with ⟨h,b⟩|⟨h,b⟩
  · let l := A (east f) * x
    let r := A p * x⁻¹ * (y * A (west f) * y⁻¹)⁻¹ * (A (south f))⁻¹
    rw [←direct_mean c l r]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    change φ (route w (picked p) (oneEdge p u * A)) = φ (l*u*r)
    rw [route,untouched e,untouched s,untouched (distinct a b),h,inserted]
    simp only [l,r,x,y,f,mul_assoc]
  · let l := A (east f) * (x * A (north f) * x⁻¹) * y * (A p)⁻¹
    let r := y⁻¹ * (A (south f))⁻¹
    rw [←reverse_mean c l r]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    change φ (route w (picked p) (oneEdge p u * A)) = φ (l*u⁻¹*r)
    rw [route,untouched e,untouched s,untouched (distinct a b),h,inserted]
    simp only [l,r,x,y,f,mul_inv_rev,inv_inv,mul_assoc]

theorem other_route (w : Twist n) (u : SU2) (A : Config n) {p r : Link n}
    (a : p ∈ pivots n) (b : r ∈ pivots n) (e : r ≠ p) (s : priority r ≤ priority p) :
    route w (picked r) (oneEdge p u * A) = route w (picked r) A := by
  have t {l} (q : Earlier r l) : l ≠ p := by
    intro h
    subst l
    exact (not_lt_of_ge s) (q a)
  have v := top r b
  rw [route,route,untouched (t v.base₁),untouched (t v.base₂)]
  rcases v.far with ⟨h,g⟩|⟨h,g⟩ <;> rw [h,untouched (t g),untouched e]

#print axioms XuGap.MagneticGrid.WilsonPatch.Twist
#print axioms XuGap.MagneticGrid.WilsonPatch.route
#print axioms XuGap.MagneticGrid.WilsonPatch.route_cont
#print axioms XuGap.MagneticGrid.WilsonPatch.average_pivot
#print axioms XuGap.MagneticGrid.WilsonPatch.other_route

end XuGap.MagneticGrid.WilsonPatch
