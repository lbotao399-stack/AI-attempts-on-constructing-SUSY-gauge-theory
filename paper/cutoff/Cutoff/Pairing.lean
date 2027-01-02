import Cutoff.Planes
import YM.CF.Fock.Salary

/-! # A positive determinant path on the reference plane -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n] {P : Op n}

omit [LinearOrder n] in
lemma plane_semidef (p : IsStarProjection P) : Matrix.PosSemidef P := by
  have j := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [← Matrix.star_eq_conjTranspose,p.isSelfAdjoint.star_eq,p.isIdempotentElem.eq] at j

lemma padded_semidef (p : IsStarProjection P) (s : Finset n) :
    Matrix.PosSemidef (padded s P) := by
  have h := cutM_idp s
  have j := (plane_semidef p).conjTranspose_mul_mul_same (cutM s)
  rw [← Matrix.star_eq_conjTranspose,h.isSelfAdjoint.star_eq] at j
  exact j.add (plane_semidef h.one_sub)

def approach (P : Op n) (u : ℝ) : Op n := u • (1:Op n) + (1-u) • P

omit [Fintype n] in
lemma approach_cont (P : Op n) : Continuous (approach P) :=
  (continuous_id.smul continuous_const).add ((continuous_const.sub continuous_id).smul continuous_const)

lemma padded_path (s : Finset n) (P : Op n) (u : ℝ) :
    padded s (approach P u) = approach (padded s P) u := by
  unfold padded approach
  rw [mul_add,add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    mul_one,(cutM_idp s).isIdempotentElem.eq]
  module

lemma minor_pos (h : IsStarProjection P) (s : Finset n) {u : ℝ} (l : 0 < u) (r : u ≤ 1) :
    0 < quant (approach P u) s s := by
  rw [Fock.principal,padded_path]
  exact ((Matrix.PosDef.one.smul l).add_posSemidef
    ((padded_semidef h s).smul (sub_nonneg.mpr r))).det_pos

end Paper.CutComparison
end

/-! ## The phase at the endpoint of the positive path -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

lemma real_branch {z : ℂ} (h : 0 < z ^ 2) : z.re ≠ 0 ∧ z.im = 0 := by
  rw [sq,Complex.lt_def,Complex.zero_re,Complex.zero_im,Complex.mul_re,Complex.mul_im] at h
  have k : z.re ≠ 0 := by
    intro e
    rw [e,zero_mul] at h
    nlinarith [h.1]
  exact ⟨k,(mul_eq_zero.mp (show z.re * z.im = 0 by nlinarith [h.2])).resolve_left k⟩

theorem path_branch {f : ℝ → ℂ} (c : Continuous f) (a : f 1 = 1)
    (s : ∀ u ∈ Set.Ioc (0:ℝ) 1, 0 < f u ^ 2) : 0 ≤ f 0 := by
  have t (u : ℝ) (h : u ∈ Set.Ioc (0:ℝ) 1) : 0 ≤ f u := by
    refine Complex.nonneg_iff.mpr ⟨?_, (real_branch (s u h)).2.symm⟩
    by_contra! w
    have y := intermediate_value_Icc h.2 (Complex.continuous_re.comp c).continuousOn
    obtain ⟨v,hv,e⟩ := y (show (0:ℝ) ∈ Set.Icc ((f u).re) ((f 1).re) from ⟨w.le,by simp [a]⟩)
    exact (real_branch (s v ⟨h.1.trans_le hv.1,hv.2⟩)).1 e
  have j : closure (Set.Ioc (0:ℝ) 1) ⊆ {u | 0 ≤ f u} :=
    closure_minimal (fun u h => t u h) (isClosed_le continuous_const c)
  rw [closure_Ioc (zero_ne_one : (0:ℝ) ≠ 1)] at j
  exact j (Set.left_mem_Icc.mpr zero_le_one)

end Paper.CutComparison
end

/-! ## The compressed constant pairing has unit norm -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n] {P C : Op n}

omit [LinearOrder n] in
lemma body_is (h : IsStarProjection P) (e : P*C=C*Pᵀ) :
    Fock.body P C = P*C := by
  rw [Fock.body,cc,h.isSelfAdjoint.star_eq,Matrix.mul_assoc,← e,
    ← Matrix.mul_assoc,h.isIdempotentElem.eq]

lemma stage_is (h : IsStarProjection P) (e : P*C=C*Pᵀ) :
    stage P C = C := by
  have j : (1-P)*C=C*(1-P)ᵀ := by
    rw [transpose_sub,transpose_one,sub_mul,one_mul,mul_sub,mul_one,e]
  rw [stage,body_is h e,body_is h.one_sub j,← add_mul,add_sub_cancel,one_mul]

lemma paired_sea (h : IsStarProjection P) (e : P*C=C*Pᵀ) (u : C ∈ unitary _)
    (l : Cᵀ = -C) : Sea P (filled P C) := by
  have r : shrinkV P C = 1 := by
    rw [shrinkV,body_is h e,star_mul,h.isSelfAdjoint.star_eq,← Matrix.mul_assoc,
      Matrix.mul_assoc P,u.2,mul_one,h.isIdempotentElem.eq,add_sub_cancel]
  constructor
  · rw [filled,← act_mul,(line_proj h).isIdempotentElem.eq]
  have d := determinant_filled h l
  rw [r,det_one,norm_one] at d
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 4 ≠ 0)).mp
    (d.symm.trans (one_pow 4).symm)

lemma relay_is (h : IsStarProjection P) (e : P*C=C*Pᵀ) (u : C ∈ unitary _) (A : Op n) :
    relay P C (A*C) = P*A*P + (1-P) := by
  have k : IsUnit C := ⟨⟨C,star C,u.2,u.1⟩,rfl⟩
  rw [relay,stage_is h e,Fock.body,cc,h.isSelfAdjoint.star_eq,Matrix.mul_assoc P,
    Matrix.mul_assoc A,← e,← Matrix.mul_assoc A,← Matrix.mul_assoc P,
    Matrix.mul_assoc _ C,(live k).1,mul_one,← Matrix.mul_assoc]

end Paper.CutComparison
end

/-! ## The squared amplitude in a fixed determinant line -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n] {Q P C : Op n}

lemma reference_value (h : IsStarProjection Q) (e : Q*C=C*Qᵀ) (u : C ∈ unitary _)
    (l : Cᵀ = -C) : inner ℂ (filled Q C) (pairWave C) = 1 := by
  have b := paired_sea h e u l
  calc
    _ = inner ℂ (filled Q C) (filled Q C) := by
      conv_rhs => rhs; rw [filled]
      rw [← act_inner,(line_proj h).isSelfAdjoint.star_eq,b.1]
    _ = 1 := by rw [inner_self_eq_norm_sq_to_K,b.2]; simp

theorem path_square (h : IsStarProjection Q) (e : Q*C=C*Qᵀ) (u : C ∈ unitary _)
    (l : Cᵀ = -C) (A : Op n) (k : A*C=C*Aᵀ) :
    (inner ℂ (filled Q C) (pairWave (A*C)))^2 = det (Q*A*Q+(1-Q)) := by
  obtain ⟨U,s,rfl⟩ := spot_projection Q h
  have j : (A*C)ᵀ = -(A*C) := by rw [transpose_mul,l,neg_mul,← k]
  have g := reference_value h e u l
  have v : IsUnit (stage (twist U (cutM s)) C) := by
    rw [stage_is h e]
    exact ⟨⟨C,star C,u.2,u.1⟩,rfl⟩
  rw [placed,inner_smul_left,← stratum] at g
  rw [placed,inner_smul_left,← stratum,mul_pow,strata U s l j v,relay_is h e u,
    mul_left_comm,← mul_pow,g,one_pow,mul_one]

end Paper.CutComparison
end

/-! ## Positivity for the pairing on an arbitrary reference plane -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n] {Q P C : Op n}

lemma compressed_positive (h : IsStarProjection Q) (g : IsStarProjection P)
    {u : ℝ} (l : 0 < u) (r : u ≤ 1) :
    0 < det (Q*approach P u*Q + (1-Q)) := by
  obtain ⟨U,s,rfl⟩ := spot_projection Q h
  have j : twist (star U) (approach P u) = approach (twist (star U) P) u := by
    unfold approach
    simp only [← Complex.coe_smul, map_add, twist_scalar, map_one]
  rw [← det_twist (star U),map_add,map_mul,map_mul,map_sub,map_one,twist_inv,j]
  have a := minor_pos (g.map (twist (star U))) s l r
  rwa [Fock.principal] at a

theorem path_positive (h : IsStarProjection Q) (e : Q*C=C*Qᵀ) (u : C ∈ unitary _)
    (l : Cᵀ = -C) (g : IsStarProjection P) (b : P*C=C*Pᵀ) :
    0 ≤ inner ℂ (filled Q C) (pairWave (P*C)) := by
  let f (x : ℝ) := inner ℂ (filled Q C) (pairWave (approach P x*C))
  have c : Continuous f :=
    continuous_const.inner (𝕜:=ℂ) (pairWave_cont.comp ((approach_cont P).mul continuous_const))
  have a : f 1 = 1 := by simpa [f,approach] using reference_value h e u l
  have s (x : ℝ) (m : x ∈ Set.Ioc (0:ℝ) 1) : 0 < f x ^ 2 := by
    have j : approach P x*C=C*(approach P x)ᵀ := by
      simp only [approach,transpose_add,transpose_smul,transpose_one,add_mul,mul_add,
        Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,b]
    rw [show f x ^ 2 = _ from path_square h e u l (approach P x) j]
    exact compressed_positive h g m.1 m.2
  simpa [f,approach] using path_branch c a s

end Paper.CutComparison
end

/-! ## Reduction to one coefficient at equal rank -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n] {Q P C : Op n}

lemma line_product (h : IsStarProjection Q) (r : P.trace = Q.trace) :
    lineOp Q * lineOp P = lineOp Q * quant P := by
  let L := ∑ k ∈ range (Fintype.card n + 1), chooseK (Fintype.card n) k Q.trace • selector n k
  have i : lineOp P = quant P * L := by rw [lineOp,r]
  have j : quant P * L = L * quant P := by
    simp only [L,Finset.mul_sum,Finset.sum_mul,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
      selector_quant]
  have a := (line_proj h).isIdempotentElem.eq
  change lineOp Q * (quant Q * L) = lineOp Q at a
  rw [← mul_assoc,quant_line h] at a
  rw [i,j,← mul_assoc,a]

lemma equal_rank (h : IsStarProjection Q) (g : IsStarProjection P)
    (b : P*C=C*Pᵀ) (r : P.trace = Q.trace) :
    inner ℂ (filled Q C) (filled P C) = inner ℂ (filled Q C) (pairWave (P*C)) := by
  have w : P*C*Pᵀ = P*C := by
    rw [Matrix.mul_assoc,← b,← Matrix.mul_assoc,g.isIdempotentElem.eq]
  have a := (line_proj h).isSelfAdjoint.star_eq
  rw [filled,filled,← a,act_inner,act_inner,
    ← act_mul,line_product h r,act_mul,pair_cov,w]

end Paper.CutComparison
end

/-! ## The amplitude agrees with its modulus, with no rank restriction -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n] {Q P C : Op n}

lemma inner_nonnegative (h : IsStarProjection Q) (g : IsStarProjection P)
    (e : Q*C=C*Qᵀ) (b : P*C=C*Pᵀ) (u : C ∈ unitary _) (l : Cᵀ = -C) :
    0 ≤ inner ℂ (filled Q C) (filled P C) := by
  by_cases r : P.trace = Q.trace
  · rw [equal_rank h g b r]
    exact path_positive h e u l g b
  have z : det (overlapPair Q P) = 0 := not_ne_iff.mp fun a => r (overlap_trace h g a)
  rw [sea_det h g (paired_sea h e u l) (paired_sea g b u l)] at z
  have j : inner ℂ (filled Q C) (filled P C) = 0 := by simpa using z
  exact j.ge

theorem inner_oriented (h : IsStarProjection Q) (g : IsStarProjection P)
    (e : Q*C=C*Qᵀ) (b : P*C=C*Pᵀ) (u : C ∈ unitary _) (l : Cᵀ = -C) :
    (‖inner ℂ (filled Q C) (filled P C)‖:ℂ) = inner ℂ (filled Q C) (filled P C) := by
  obtain ⟨a,j⟩ := Complex.nonneg_iff.mp (inner_nonnegative h g e b u l)
  have w : ((inner ℂ (filled Q C) (filled P C)).re:ℂ) = inner ℂ (filled Q C) (filled P C) :=
    Complex.ext rfl j
  rw [← w,Complex.norm_of_nonneg a]

end Paper.CutComparison
end
