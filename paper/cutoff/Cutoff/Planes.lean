import YM.CF.Fock.Volume
import YM.CF.Fock.Ratio

/-! # A determinant of two projections, including unequal ranks -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*}

/-- This is the massless overlap in terms of the reference plane Q
and the Wilson plane P. -/
def overlapPair [DecidableEq n] [Fintype n] (Q P : Op n) := Q * P + (1-Q) * (1-P)

variable [LinearOrder n] [Fintype n]

lemma overlap_trace {Q P : Op n} (h : IsStarProjection Q) (g : IsStarProjection P)
    (a : (overlapPair Q P).det ≠ 0) : P.trace = Q.trace := by
  let A := overlapPair Q P
  have j : A * P = Q * A := by
    have w := h.isIdempotentElem.eq
    have v := g.isIdempotentElem.eq
    unfold A overlapPair
    rw [add_mul,mul_assoc,v,mul_assoc,show (1-P)*P=0 by rw [sub_mul,one_mul,v,sub_self],mul_zero,add_zero,
      mul_add,← mul_assoc,w,← mul_assoc Q (1-Q),show Q*(1-Q)=0 by rw [mul_sub,mul_one,w,sub_self],zero_mul,add_zero]
  have p : IsUnit A.det := isUnit_iff_ne_zero.mpr a
  rw [← Matrix.one_mul P, ← Matrix.nonsing_inv_mul A p,Matrix.mul_assoc,j,
    Matrix.trace_mul_comm,Matrix.mul_assoc,Matrix.mul_nonsing_inv A p,Matrix.mul_one]

lemma det_scale_cut (s : Finset n) (z : ℂ) :
    det (cutM s + z • (1 - cutM s)) = z ^ sᶜ.card := by
  have e : cutM s + z • (1-cutM s) =
      diagonal (fun i => if i ∈ s then (1:ℂ) else z) := by
    ext i j
    by_cases h : i=j
    · subst j
      by_cases m : i ∈ s <;> simp [cutM,m]
    simp [cutM,h]
  rw [e,det_diagonal]
  have r (i : n) : (if i ∈ s then (1:ℂ) else z) = if i ∈ sᶜ then z else 1 := by
    simp
  simp_rw [r]
  rw [← prod_filter,show univ.filter (fun i => i ∈ sᶜ) = sᶜ by ext; simp,prod_const]

lemma det_scale {P : Op n} (g : IsStarProjection P) (s : Finset n)
    (h : P.trace = s.card) (z : ℂ) :
    det (P + z • (1-P)) = z ^ sᶜ.card := by
  obtain ⟨U,t,rfl⟩ := spot_projection P g
  rw [trace_twist,trace_cut] at h
  have m : t.card = s.card := by exact_mod_cast h
  have v := det_twist U (cutM t + z • (1 - cutM t))
  rw [map_add,twist_scalar,map_sub,map_one,det_scale_cut,card_compl,m] at v
  rw [card_compl]
  exact v

end Paper.CutComparison
end

/-! ## Principal minor formula without an invertibility condition -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]

lemma overlap_factor {Q P : Op n} (h : IsStarProjection Q) (g : IsStarProjection P) (z : ℂ) :
    (overlapPair Q P + z • ((1-Q)*P)) * (P+z • (1-P)) =
      (Q+z • (1-Q)) * (Q*P+(1-Q)) := by
  have w := h.isIdempotentElem.eq
  have v := g.isIdempotentElem.eq
  have l : (1-P)*P = 0 := by rw [sub_mul,one_mul,v,sub_self]
  have r : P*(1-P) = 0 := by rw [mul_sub,mul_one,v,sub_self]
  have a : Q*(1-Q) = 0 := by rw [mul_sub,mul_one,w,sub_self]
  have b : (1-Q)*Q = 0 := by rw [sub_mul,one_mul,w,sub_self]
  have t : (1-Q)*(1-Q) = 1-Q := h.one_sub.isIdempotentElem.eq
  have u : (1-P)*(1-P) = 1-P := g.one_sub.isIdempotentElem.eq
  have f : (1-Q)*(1-P)+(1-Q)*P = 1-Q := by rw [← mul_add,sub_add_cancel,mul_one]
  calc
    _ = Q*P + z • ((1-Q)*(1-P)+(1-Q)*P) := by
      simp only [overlapPair,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,mul_assoc,
        l,r,v,u,mul_zero,smul_zero,zero_add,add_zero,smul_add,add_assoc]
      abel
    _ = _ := by
      rw [f]
      simp only [add_mul,mul_add,Matrix.smul_mul,← mul_assoc,w,a,b,t,
        smul_zero,zero_add,add_zero]

lemma padded_factor (s : Finset n) (P : Op n) :
    det (cutM s * P + (1-cutM s)) = det (padded s P) := by
  let Q := cutM s
  have h : Q * Q = Q := (cutM_idp s).isIdempotentElem.eq
  have e := det_one_add_mul_comm Q (Q*(P-1))
  rw [← Matrix.mul_assoc,h,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,h] at e
  exact (congrArg det (show Q*P+(1-Q) = 1+(Q*P-Q) by abel)).trans
    (e.trans (congrArg det (show 1+(Q*P*Q-Q) = Q*P*Q+(1-Q) by abel)))

theorem det_same (s : Finset n) {P : Op n} (g : IsStarProjection P)
    (h : P.trace = s.card) : det (overlapPair (cutM s) P) = quant P s s := by
  let L (z : ℂ) := overlapPair (cutM s) P + z • ((1-cutM s)*P)
  have v (z : ℂ) (e : z ≠ 0) : (L z).det = quant P s s := by
    have a := congrArg det (overlap_factor (cutM_idp s) g z)
    rw [det_mul,det_scale g s h,det_mul,det_scale_cut,padded_factor,← Fock.principal,mul_comm] at a
    exact mul_left_cancel₀ (pow_ne_zero _ e) a
  have f : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have j : closure ({0}ᶜ : Set ℂ) ⊆ {z | (L z).det = quant P s s} :=
    closure_minimal (fun z hz => v z hz) (isClosed_eq f.matrix_det continuous_const)
  rw [closure_compl_singleton] at j
  have a : (L 0).det = quant P s s := j (Set.mem_univ _)
  simpa only [L,zero_smul,add_zero] using a

end Paper.CutComparison
end

/-! ## The line projector agrees with the two-plane determinant -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]

lemma line_diagonal {P : Op n} (g : IsStarProjection P) (s : Finset n) :
    lineOp P s s = if P.trace = s.card then quant P s s else 0 := by
  obtain ⟨U,t,rfl⟩ := spot_projection P g
  rw [lineOp,trace_twist,trace_cut]
  simp_rw [choose_nat _ _ _ (card_le_univ _),ite_smul,one_smul,zero_smul]
  rw [sum_ite_eq,if_pos (mem_range.mpr (Nat.lt_add_one_of_le (card_le_univ _))),
    selector]
  simp only [cutM,Matrix.mul_diagonal]
  by_cases e : s.card = t.card
  · simp [e]
  simp [e,Ne.symm e]

theorem det_line {P : Op n} (g : IsStarProjection P) (s : Finset n) :
    det (overlapPair (cutM s) P) = lineOp P s s := by
  rw [line_diagonal g]
  split
  · exact det_same s g ‹_›
  rename_i e
  exact not_ne_iff.mp fun a => e ((overlap_trace (cutM_idp s) g a).trans (trace_cut s))

lemma trace_line_cut (P : Op n) (s : Finset n) :
    trace (lineOp (cutM s) * lineOp P) = lineOp P s s := by
  rw [cutLine,trace,Finset.sum_eq_single s]
  · simp [cutM,Matrix.diagonal_mul]
  · intro t _ k
    simp [cutM,Matrix.diagonal_mul,k]
  simp

end Paper.CutComparison
end

/-! ## Determinant and squared Fock vacuum amplitude -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]
variable {Q P : Op n} (h : IsStarProjection Q) (g : IsStarProjection P)
include h g

theorem det_two_planes :
    det (overlapPair Q P) = trace (lineOp Q * lineOp P) := by
  obtain ⟨U,s,rfl⟩ := spot_projection Q h
  rw [← det_twist (star U),← trace_twist (quantU (star U)),map_mul,
    ← line_twist,← line_twist,twist_inv,trace_line_cut]
  rw [overlapPair,map_add,map_mul,map_mul,map_sub,map_sub,map_one,twist_inv]
  exact det_line (g.map _) s

variable {u v : Wave n} (a : Sea Q u) (b : Sea P v)
include a b

lemma three_lines :
    lineOp Q * lineOp P * lineOp Q = (inner ℂ u v * inner ℂ v u) • lineOp Q := by
  apply op_columns
  intro i
  rw [act_smul,act_mul,act_mul,a.scalar h (basisKet i),map_smul,b.scalar g u,map_smul,map_smul,
    a.scalar h v,smul_smul,smul_smul,smul_smul]
  congr 1
  ring

theorem sea_det :
    det (overlapPair Q P) = (‖inner ℂ u v‖:ℂ)^2 := by
  rw [det_two_planes h g]
  have j := congrArg trace (three_lines h g a b)
  rw [trace_mul_comm _ (lineOp Q),← mul_assoc,(line_proj h).isIdempotentElem.eq,
    trace_smul,line_trace h,smul_eq_mul,mul_one,← inner_conj_symm v u,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_pow] at j
  exact j

end Paper.CutComparison
end
