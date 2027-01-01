import ChargeLimit.FlatDet.Massive

/-! Color diagonality passes to the inverse by commutation with the three color projections. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatDet

open Matrix
open Propagator (green flat Clean)
variable {n : Type} [Fintype n] [DecidableEq n] {A B E F U : Matrix n n ℂ}
  {x y t a b m : ℝ} {N : ℕ+} {cut : Paper.Lattice N} {V : GaugeField N}

variable {H : FieldOp N}

def project (N : ℕ+) (i : Fin 3) : FieldOp N :=
  Matrix.diagonal fun p => if p.2.2 = i then 1 else 0

lemma color_commute (hc : Clean H) (i : Fin 3) : project N i * H = H * project N i := by
  ext p q
  rw [project,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h : p.2.2 = q.2.2
  · rw [h,mul_comm]
  rw [hc _ _ h,mul_zero,zero_mul]

lemma clean_inverse (hc : Clean H) (hu : IsUnit H.det) : Clean H⁻¹ := by
  intro p q hp
  have he : project N p.2.2 * H⁻¹ = H⁻¹ * project N p.2.2 := by
    have hh := congrArg (fun A => H⁻¹ * A * H⁻¹) (color_commute hc p.2.2)
    simp only [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.one_mul,
      Matrix.mul_nonsing_inv_cancel_right _ _ hu] at hh
    exact hh.symm
  have hh := congrArg (fun A : FieldOp N => A p q) he
  simpa only [project,Matrix.diagonal_mul,Matrix.mul_diagonal,if_true,if_neg hp.symm,
    one_mul,mul_zero] using hh

def base (cut : Paper.Lattice N) (m : ℝ) := massive cut (trivialField N) m

lemma clean (cut : Paper.Lattice N) (m : ℝ) : Clean (base cut m) := by
  have hc := (Clean.one (N:=N)).scale (m:ℂ)
  have hd := (Propagator.flat_free cut).color.scale ((1-m:ℝ):ℂ)
  rw [Complex.coe_smul] at hc hd
  exact hc.add hd

lemma base_unit (cut : Paper.Lattice N) (hm : 0 ≤ m) (hl : m ≤ 1) :
    IsUnit (base cut m).det := by
  rcases hm.eq_or_lt with he|he
  · rw [← he,base,massless]
    have hu := congrArg Matrix.det (Propagator.right cut)
    rw [Matrix.det_mul,Matrix.det_one] at hu
    apply isUnit_iff_ne_zero.mpr
    intro h
    change (flat cut).det = 0 at h
    rw [h,zero_mul] at hu
    exact zero_ne_one hu
  exact massive_unit cut trivial_regular he hl

end ChargeLimit.FlatDet
