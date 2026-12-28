import ShiftCapture
import GraphReality
import SmoothTransfer
import MatrixSchur
import WordPrice
import EdgePrice

/-!
# The original comparison and the occupied graph at U
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Module Submodule
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op Config Site)
open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {n K : ℕ} [NeZero n] {U : Config n} {ε δ B C D t : ℝ}

/-- A single band on the sampled configuration. The unperturbed
matrix, its rank and both reconstruction tests are absent. -/
structure Band (U : Config n) (B : ℝ) where
  H : Op n
  C₀ : Op n
  w : Slot n → Slot n → ℝ
  hw : ∀ i j, 1 ≤ w i j
  hd : ∀ i, w i i=1
  ht : ∀ i j k, w i k ≤ w i j*w j k
  hs : ∀ i j, w i j=w j i
  hh : H*H=H
  hH : Hᴴ=H
  hc : H*C₀=0
  ch : C₀*H=C₀
  A : ℝ
  b : ℝ
  ha : 0≤A
  hb : 0≤b
  hb' : b<1
  hHr : rowBound w H A
  hHc : colBound w H A
  hCr : rowBound w C₀ b
  hCc : colBound w C₀ b
  small : 2*b+b*b+(A+b)*(b*b/(1-b*b))*(A+b) ≤ B*(n:ℝ)⁻¹^2
  transport : ∀ u, onFields (H+C₀) (gridJ physicalJ u) =
    gridJ physicalJ (onFields (H+C₀) u)
  width : ℕ
  comparison : ∀ u, ‖bandDirac H u - word width (seam U) (asSite u)‖ ≤ B*(n:ℝ)⁻¹^2*‖u‖

def Band.F (d : Band U B) := graphF d.H d.C₀

theorem band_graph (d : Band U B) :
    (∀ u, ((occupied d.F).orthogonalProjection u : Fields n) = onFields d.F u) ∧
    occupied d.F = LinearMap.range (onFields (d.H+d.C₀)) ∧ d.Fᴴ = d.F ∧
    (∀ u, ‖onFields d.F u - onFields d.H u‖ ≤ B*(n:ℝ)⁻¹^2*‖u‖) := by
  obtain ⟨p,r,s,_⟩ := onFields_graph d.w d.hw d.hd d.ht d.hs d.H d.C₀ d.hh d.hH d.hc d.ch
    d.A d.b d.ha d.hb d.hb' d.hHr d.hHc d.hCr d.hCc
  have h : d.Fᴴ = d.F := (graph_exact_weighted_closure d.w d.hw d.hd d.ht d.hs
    d.H d.C₀ d.hh d.hH d.hc d.ch d.A d.b d.ha d.hb d.hb' d.hHr d.hHc d.hCr d.hCc).1
  refine ⟨p,r,h,?_⟩
  intro u
  have eq : onFields d.F u - onFields d.H u = onFields (d.F-d.H) u := by
    apply (flatten n).injective
    rw [map_sub,flatten_onFields,flatten_onFields,flatten_onFields,sub_mulVec]
  have b0 := d.hb
  have a0 := d.ha
  have b2 : 0 < 1-d.b*d.b := by nlinarith [d.hb']
  rw [eq]
  refine (matrix_row_bound d.w d.hw d.hs (d.F-d.H) (by rw [conjTranspose_sub,h,d.hH]) ?_ s u).trans
    (mul_le_mul_of_nonneg_right d.small (norm_nonneg _))
  positivity

omit [NeZero n] in
theorem band_sub (M F : Op n) (v : Fields n) :
    ‖bandDirac M v - bandDirac F v‖ = ‖onFields M v - onFields F v‖ := by
  rw [band_action,band_action,←map_sub,LinearIsometryEquiv.norm_map,sub_sub_sub_cancel_right]

theorem band_moved (d : Band U B) (hD : 0 ≤ D) (p : pathPrice D)
    (q : U ∈ patch (reference ε n) ((n:ℝ)⁻¹^4)) :
    moved d.F ε d.width |2*B+D| := by
  intro u
  have a := norm_sub_le_norm_sub_add_norm_sub (bandDirac d.F u) (bandDirac d.H u)
    (word d.width (seam (reference ε n)) (asSite u))
  rw [band_sub] at a
  have w := p n (by positivity) (seam_chord _ _ q) d.width u
  have e := (norm_sub_le_norm_sub_add_norm_sub (bandDirac d.H u) _ _).trans
    (add_le_add (d.comparison u) w)
  refine (a.trans (add_le_add ((band_graph d).2.2.2 u) e)).trans ?_
  have b : (n:ℝ)⁻¹^4 ≤ (n:ℝ)⁻¹^2 :=
    pow_le_pow_of_le_one (mesh_range n).1 (mesh_range n).2 (by decide)
  linarith only [mul_le_mul_of_nonneg_right (le_abs_self (2*B+D))
    (by positivity : 0 ≤ (n:ℝ)⁻¹^2*‖u‖),mul_le_mul_of_nonneg_right b
      (by positivity : 0 ≤ D*‖u‖)]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.band_graph
#print axioms XuGap.MagneticGrid.band_sub
#print axioms XuGap.MagneticGrid.band_moved
