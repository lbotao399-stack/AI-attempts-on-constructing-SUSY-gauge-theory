import SectorGap.JetReading

/-!
# Color changes of smooth classical fields

Use the adjoint representation on the real gauge potential and its
complexification on the gluino coefficients. The product rule is not
needed here because the color frame is constant over spacetime.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry XuGap.ActualFiniteSU2OverlapU01
open SectorGap.LocalOrder.Quartic (rotated)
open scoped ContDiff
namespace SectorGap.LocalOrder.Jets

variable (u : SU2)

def frame : Vector →L[ℝ] Vector :=
  (({ toFun := fun v a => ∑ i, rotated u a i * v i
      map_add' := by intro v w; funext a; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by intro c v; funext a; simp [Finset.mul_sum,mul_left_comm] } :
      Vector →ₗ[ℂ] Vector).restrictScalars ℝ).toContinuousLinearMap

theorem frame_apply (v : Vector) (a : Fin 3) :
    frame u v a = ∑ i, rotated u a i * v i := rfl

private theorem reorder (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ) :
    ∑ i, ∑ j, ∑ b, ∑ c, f i j b c = ∑ b, ∑ c, ∑ i, ∑ j, f i j b c := by
  have e := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun ij bc : Fin 3 × Fin 3 => f ij.1 ij.2 bc.1 bc.2)
  simpa only [Fintype.sum_prod_type] using e

theorem frame_cross (v w : Vector) : cross (frame u v) (frame u w) = frame u (cross v w) := by
  funext a
  rw [← orient_value,frame_apply]
  have t (i j : Fin 3) : orient a i j * (frame u v i * frame u w j) =
      ∑ b, ∑ c, orient a i j * rotated u i b * rotated u j c * (v b * w c) := by
    simp only [frame_apply,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  simp_rw [t]
  rw [reorder]
  simp only [← Finset.sum_mul,orient_turn]
  simp only [Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← orient_value]
  simp only [Finset.mul_sum,mul_assoc]

def rotatedField (Φ : Smooth) : Smooth where
  A μ x a := ∑ i, adjColor u a i * Φ.A μ x i
  A_smooth μ := contDiff_pi.mpr fun _ =>
    ContDiff.sum fun i _ => contDiff_const.mul (contDiff_pi.mp (Φ.A_smooth μ) i)
  size := Φ.size
  ψ k α x := frame u (Φ.ψ k α x)
  ψ_smooth k α := (frame u).contDiff.comp (Φ.ψ_smooth k α)

theorem rotated_pot (Φ : Smooth) (μ : Fin 4) :
    (rotatedField u Φ).pot μ = fun x => frame u (Φ.pot μ x) := by
  funext x a
  simp [Smooth.pot,rotatedField,frame_apply,rotated]

theorem frame_partial (μ : Fin 4) {v : Field} (h : ContDiff ℝ ∞ v) :
    partialD μ (fun x => frame u (v x)) = fun x => frame u (partialD μ v x) := by
  funext x
  have t := (frame u).hasFDerivAt.comp x ((h.differentiable (by norm_num) x).hasFDerivAt)
  unfold partialD
  rw [show (fun x => frame u (v x)) = (frame u) ∘ v from rfl,t.fderiv]
  rfl

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.frame_cross
#print axioms SectorGap.LocalOrder.Jets.rotated_pot
#print axioms SectorGap.LocalOrder.Jets.frame_partial
