import Mathlib.Analysis.Complex.Polynomial.Basic
import D4Bridge.LineTable

/-! The two measurements on the diagonal and one shear give the complete law on the stabilizer of the first spin line. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
variable {A : Λ →* Module.End ℂ V} {u g w : Λ}
    (diag : ∀ {l : Λ} {t : ℂ}, t ≠ 0 → B.matrix l = torusSpin t → lineAt F B A l t)
    (shear : B.matrix u = upperSpin 1) (us : lineAt F B A u 1)

theorem pull_matrix {a b : Λ} {Y : Module.End ℂ WeylPair}
    (e : B.matrix a * Y = B.matrix b) : B.matrix (a⁻¹*b) = Y := by
  rw [map_mul,← e,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

theorem pull_column {a b : Λ} {x y : WeylPair}
    (e : B.matrix a y = B.matrix b x) : B.matrix (a⁻¹*b) x = y := by
  rw [map_mul,Module.End.mul_apply,← e,← Module.End.mul_apply,← map_mul,inv_mul_cancel,
    map_one,Module.End.one_apply]

include diag shear us in
theorem all_shears {z : ℂ} (e : B.matrix g = upperSpin z) :
    lineAt F B A g 1 := by
  by_cases h : z = 0
  · apply diag one_ne_zero
    rw [e,h]
    apply columns_ext
    intro i
    fin_cases i
    · change upperSpin 0 (spinUnit 0) = torusSpin 1 (spinUnit 0)
      rw [upper_first,torus_first,one_smul]
    · change upperSpin 0 (spinUnit 1) = torusSpin 1 (spinUnit 1)
      rw [upper_second,torus_second,zero_smul,zero_add,inv_one,one_smul]
  obtain ⟨t,r⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)
  have ht : t ≠ 0 := by
    intro c
    apply h
    simp [← r,c]
  obtain ⟨d,hd⟩ := B.full _ (torus_unit ht)
  have m : B.matrix ((d*u)⁻¹*g) = torusSpin t⁻¹ := by
    apply pull_matrix
    rw [map_mul,hd,shear,torus_shear ht,r,e]
  have k := line_mul (line_mul (diag ht hd) us) (diag (inv_ne_zero ht) m)
  rw [mul_inv_cancel_left] at k
  simpa [ht] using k

include diag shear us in
theorem full_borel {t : ℂ} (e : B.matrix g (spinUnit 0) = t • spinUnit 0) :
    lineAt F B A g t := by
  have ht : t ≠ 0 := by
    intro h
    have p := B.proper g
    rw [unitSpin,e,h,zero_smul] at p
    simp at p
  obtain ⟨d,hd⟩ := B.full _ (torus_unit ht)
  have f : B.matrix (d⁻¹*g) (spinUnit 0) = spinUnit 0 :=
    pull_column (by rw [hd,torus_first,e])
  obtain ⟨z,hz⟩ := upper_of_first (B.proper _) f
  simpa using line_mul (diag ht hd) (all_shears diag shear us hz)

#print axioms XuGap.NativeSchwartz.pull_matrix
#print axioms XuGap.NativeSchwartz.pull_column
#print axioms XuGap.NativeSchwartz.all_shears
#print axioms XuGap.NativeSchwartz.full_borel
end XuGap.NativeSchwartz
