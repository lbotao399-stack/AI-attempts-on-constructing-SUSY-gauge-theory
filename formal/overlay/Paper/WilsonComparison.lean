import Paper.GluinoGap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-! # Compare the overlap square with the covariant Laplacian

Retain the local Wilson error as a positive matrix. The three-square
identity needs no commutator estimate for its square root. -/

namespace Paper.LowModes
open Matrix YM.CF YM.CF.Lat MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
attribute [local instance] opCStarAlgebra
noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]

omit [Nonempty n] in
/-- Three positive matrices control the covariant Laplacian without
commuting the error past the positive part of the Wilson kernel. -/
theorem squares (D A R : Op n)
    (a : 0 ≤ R) (b : 0 ≤ A-1+R) (c : 0 ≤ (14:Op n)-A-2*R)
    (h : D+star D=2*(D*star D)) :
    1+D*A+A*star D-A ≤ 15*(D*star D)+2*R := by
  have s := star_right_conjugate_nonneg c D
  have t := star_right_conjugate_nonneg b (1-D)
  have u := star_right_conjugate_nonneg a (1+D)
  have e : 15*(D*star D)+2*R-(1+D*A+A*star D-A) =
      D*(14-A-2*R)*star D+(1-D)*(A-1+R)*star (1-D)+(1+D)*R*star (1+D) := by
    rw [star_sub,star_add,star_one]
    calc
      _ = 13*(D*star D)+(D+star D)+2*R-(1+D*A+A*star D-A) := by rw [h]; noncomm_ring
      _ = _ := by noncomm_ring
  exact le_of_sub_nonneg (e.symm ▸ add_nonneg (add_nonneg s t) u)

theorem positive_part {H : Op n} (s : Safe H) :
    0 ≤ polarity H * H ∧ (polarity H * H)^2 = H^2 := by
  obtain ⟨U,d,h⟩ := spectral_exists H s.self
  rw [h] at s ⊢
  rw [polarity_spectral U d s,spectral_mul,← spectral_zero U,spectral_le,spectral_pow,spectral_pow]
  constructor
  · intro i
    simp only [Pi.zero_apply,Pi.mul_apply]
    unfold signRoles
    split <;> simp_all only [one_mul,neg_one_mul] <;> linarith
  · congr 1
    funext i
    simp only [Pi.mul_apply,Pi.pow_apply]
    unfold signRoles
    split <;> ring

theorem positive_bounds {H R : Op n} (s : Safe H) (h : ‖H‖ ≤ 13)
    (a : 0 ≤ R) (b : 2 * R ≤ 1) (c : 1-R ≤ H^2) :
    0 ≤ polarity H*H-1+R ∧ 0 ≤ (14:Op n)-polarity H*H-2*R := by
  let A := polarity H * H
  obtain ⟨p,q⟩ := positive_part s
  have r : 0 ≤ 1-R := sub_nonneg.mpr ((le_add_of_nonneg_right a).trans (by rwa [← two_mul]))
  have v : 0 ≤ (1-R)*R := Commute.mul_nonneg r a ((Commute.one_left _).sub_left (Commute.refl _))
  have v' : (1-R)^2 ≤ A^2 := by
    have u : (1-R)^2 ≤ 1-R := sub_nonneg.mp (by
      rw [show 1-R-(1-R)^2=(1-R)*R by noncomm_ring]; exact v)
    exact u.trans (c.trans_eq q.symm)
  have g := CFC.sqrt_le_sqrt _ _ v'
  rw [CFC.sqrt_sq _ r,CFC.sqrt_sq _ p] at g
  have u : ‖A‖ ≤ (13:ℝ) := by
    have t : 0 ≤ H^2 := s.self.sq_nonneg
    have f : CFC.sqrt (H^2) = A := by rw [← q,CFC.sqrt_sq _ p]
    rw [← f,CFC.norm_sqrt _ t,Real.sqrt_le_left (by norm_num)]
    exact (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) h _)
  have y : A ≤ 13 := by
    have w := (CStarAlgebra.norm_le_iff_le_algebraMap A (by norm_num : (0:ℝ) ≤ 13) p).mp u
    exact w
  constructor
  · rw [show polarity H*H-1+R=A-(1-R) by dsimp [A]; abel]
    exact sub_nonneg.mpr g
  rw [show (14:Op n)-polarity H*H-2*R=(13-A)+(1-2*R) by rw [show (14:Op n) = 13+1 by norm_num]; dsimp [A]; abel]
  exact add_nonneg (sub_nonneg.mpr y) (sub_nonneg.mpr b)

theorem polar_id (W : WilsonFrame n) (s : Safe W.H) :
    (2*W.overlap-1)*(polarity W.H * W.H) = W.H0 := by
  have a : 2 * W.overlap = 1+W.chir * polarity W.H := by
    rw [two_mul,WilsonFrame.overlap,← add_smul]
    norm_num
  rw [a,add_sub_cancel_left,mul_assoc,← mul_assoc (polarity W.H),s.polar_square,one_mul,
    WilsonFrame.H,← mul_assoc,W.chirSq,one_mul]

theorem laplacian (W : WilsonFrame n) (s : Safe W.H) :
    ∑ i, W.lap i = 1+W.overlap*(polarity W.H * W.H)+
      (polarity W.H * W.H)*star W.overlap-polarity W.H * W.H := by
  have t : W.H0+star W.H0 = -1+-1+((∑ i, W.lap i)+(∑ i, W.lap i)) := by
    rw [WilsonFrame.H0,star_add,star_neg,star_one,star_sum,add_add_add_comm,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [WilsonFrame.inc,star_add,(W.lap_sa i).star_eq,star_mul,W.diff_skew,
      (W.gammaSA i).star_eq,neg_mul,← (W.spin_diff i i).eq]
    abel
  rw [← polar_id W s,star_mul,(IsSelfAdjoint.of_nonneg (positive_part s).1).star_eq,
    star_sub,star_one,two_mul,star_add] at t
  simp only [sub_mul,add_mul,mul_add,mul_sub,one_mul,mul_one] at t
  have u := congrArg (fun X : Op n => (1/2:ℝ) • X) t
  calc
    _ = 1 + (1/2:ℝ) • (-1+-1+((∑ i, W.lap i)+(∑ i, W.lap i))) := by module
    _ = _ := by rw [← u]; module

theorem overlap_normal (W : WilsonFrame n) (s : Safe W.H) :
    star W.overlap*W.overlap=W.overlap*star W.overlap := by
  have c := W.chirSq
  have d := s.polar_square
  rw [WilsonFrame.overlap]
  simp only [star_smul,star_trivial,star_add,star_one,star_mul,W.chirSA.star_eq,s.polar_star.star_eq,
    smul_mul_smul_comm,add_mul,mul_add,one_mul,mul_one]
  have a : polarity W.H*W.chir*(W.chir*polarity W.H)=1 := by
    rw [mul_assoc,← mul_assoc W.chir,c,one_mul,d]
  have b : W.chir*polarity W.H*(polarity W.H*W.chir)=1 := by
    rw [mul_assoc,← mul_assoc (polarity W.H),d,one_mul,c]
  rw [a,b]
  abel_nf

/-- An error that is small on average can be kept as an operator.
No supremum over the lattice occurs on the right hand side. -/
theorem wilson_comparison (W : WilsonFrame n) (s : Safe W.H)
    {R : Op n} (a : 0 ≤ R) (b : 2 * R ≤ 1) (c : 1-R ≤ W.H^2) :
    ∑ i, W.lap i ≤ (15:ℝ) • (star W.overlap*W.overlap)+(2:ℝ) • R := by
  obtain ⟨u,v⟩ := positive_bounds s W.bounded a b c
  have t := overlap_real W s
  rw [overlap_normal W s,two_smul,← two_mul] at t
  rw [laplacian W s,overlap_normal W s]
  have w := squares W.overlap (polarity W.H * W.H) R a u v t
  rw [show (15:ℝ) = (↑(15:ℕ):ℝ) by norm_num,Nat.cast_smul_eq_nsmul ℝ,nsmul_eq_mul,
    two_smul,← two_mul]
  exact w

/-- On the lattice the matrix acts on the twelve spin and color components
at each matter site and the shift includes the antiperiodic seam. -/
theorem lattice_comparison {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (h : Regular U)
    {R : FieldOp N} (a : 0 ≤ R) (b : 2 * R ≤ 1)
    (c : 1-R ≤ hermitianWilson cut U ^ 2) :
    (∑ i, (1-(1/2:ℝ) • (hopping cut U i+star (hopping cut U i)))) ≤
      (15:ℝ) • (star (overlap cut U)*overlap cut U)+(2:ℝ) • R := by
  have u := band adjointHom U cut (plaq_regular U h)
  rw [← hermitian_is] at c
  have t := wilson_comparison _ u a b c
  rw [overlap_is cut U h] at t
  simp_rw [← shift_is]
  exact t

end
end Paper.LowModes
