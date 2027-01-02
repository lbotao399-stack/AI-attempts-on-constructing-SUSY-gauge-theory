import ExactContacts.FluxBerezin
import ExactContacts.Edges
import ExactContacts.PhysicalEnergy

/-! # The original weighted vacuum and the nine marked coefficients -/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open LatticeGap LatticeGap.Xi LatticeMove LatticeDag.Exchange
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.MagneticGrid
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open ExactContacts.Marked ExactContacts.Curvature
namespace ExactContacts.FluxShift

variable {n : ℕ} [NeZero n]

theorem move_vacuum (b : Geometry) (d : Fin 4 → ℤ) (β : ℝ) (A : Config b.n) :
    Curvature.weight true β (move d A) = Curvature.weight true β A := by
  apply Complex.ofReal_injective
  rw [←vacuum_density_P b,←vacuum_density_P b,move_density,move_berezin b.even,map_one]

theorem move_average (b : Geometry) (d : Fin 4 → ℤ) (β : ℝ) (F : Config b.n → ℝ) :
    (∫ A, F (move d A) * Curvature.weight true β A ∂linkMeasure b.n) =
      ∫ A, F A * Curvature.weight true β A ∂linkMeasure b.n := by
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal,←integral_complex_ofReal,
    ← integral_move d (fun A => ((F A * Curvature.weight true β A : ℝ) : ℂ))]
  simp only [move_vacuum b]

def sourceAt (x : Site n) (a : Fin 3) : Obs n :=
  FreeAlgebra.ι ℂ (x,1,a) * FreeAlgebra.ι ℂ (x,0,a) - 1

omit [NeZero n] in
theorem sourceAt_read (x : Site n) (a : Fin 3) :
    ExactContacts.Marked.letters (sourceAt x a) = mark (x,a) := by
  rw [sourceAt,map_sub,map_mul,map_one,read_slot,read_slot]
  rfl

theorem sourceAt_move (d : Fin 4 → ℤ) (x : Site n) (a : Fin 3) :
    moveWord d (sourceAt x a) = sourceAt (shiftSite d x) a := by
  simp only [sourceAt,map_sub,map_mul,map_one,moveWord,subst,FreeAlgebra.lift_ι_apply,one_smul]
  rfl

theorem marks_move (e : Even n) (d : Fin 4 → ℤ) (A : Config n) (x y : Site n) (a c : Fin 3) :
    gaussian (charge * Magnetic.overlap (move d A)) (mark (x,a) * mark (y,c)) =
      gaussian (charge * Magnetic.overlap A)
        (mark (shiftSite d x,a) * mark (shiftSite d y,c)) := by
  have h := move_gaussian e d A (sourceAt x a * sourceAt y c)
  simpa only [map_mul,sourceAt_move,sourceAt_read] using h

theorem edge_move (e : Even n) (d : Fin 4 → ℤ) (β : ℝ) (A : Config n) (x y : Site n) :
    edgeDensity β x y (move d A) = edgeDensity β (shiftSite d x) (shiftSite d y) A := by
  simp only [edgeDensity,move_density,edgeWord,EmbeddingLike.apply_eq_iff_eq]
  split
  · simp only [map_zero]
  · simp only [map_sum,marks_move e]

theorem edge_translation (e : Even n) (d : Fin 4 → ℤ) (β : ℝ) (x y : Site n) :
    ExactContacts.Marked.edge β (shiftSite d x) (shiftSite d y) =
      ExactContacts.Marked.edge β x y := by
  apply Complex.ofReal_injective
  unfold ExactContacts.Marked.edge
  rw [←integral_complex_ofReal,←integral_complex_ofReal,
    ← integral_move d (fun A => ((edgeDensity β x y A).re : ℂ))]
  simp only [edge_move e]

end ExactContacts.FluxShift
