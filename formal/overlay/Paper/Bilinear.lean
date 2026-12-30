import Paper.Partition
import Paper.Vary
import Paper.Invariance

/-! # The chiral bilinears of the target theorem

The field `σ = λ + ξ`, with a Gaussian `ξ` at each site, rotates by a local substitution. Its bilinears are those of `λ` plus a
constant. This is the constant that `latticeField` subtracts. -/
namespace Paper
open Matrix Complex MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
section
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- The Gaussian integral over the first variables factors out. -/
lemma second_integral (A B : Matrix n n ℂ) (y : Grass n) : berezinOn (gaussianOn (fromBlocks A 0 0 B)*subst second y)=
    body (partialIntegral (subst first (gaussianOn A)))*berezinOn (gaussianOn B*y) := by
  have c : subst first (gaussianOn A) ∈ Central (n ⊕ n) := by
    change subst first (grassExp (form _)) ∈ _
    rw [exp_subst _ (form_body _),subst_form]; exact exp_central (form_even _)
  rw [gaussian_blocks,mul_assoc,← map_mul,← Subalgebra.mem_center_iff.mp c,partial_spec]
  conv_lhs => rw [partial_first,smul_mul_assoc,one_mul,map_smul,smul_eq_mul]
variable {C B : Matrix n n ℂ} (a : Cᵀ=-C) (s : C*C=-1)
include a in
lemma block_slope (r : n) : slopeForm (fromBlocks (-C) 0 0 B) (Sum.inl r)=∑ q, C r q • (gen (Sum.inl q) : Grass (n ⊕ n)) := by
  unfold slopeForm
  simp only [Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,Matrix.zero_apply,sub_self,zero_smul,Finset.sum_const_zero,
    add_zero,Matrix.neg_apply,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have : C q r=-C r q := congrFun (congrFun a r) q
  rw [this]; congr 1; ring
include a s in
/-- Integration by parts in the Gaussian variable. -/
lemma gaussian_parts (Y : Grass (n ⊕ n)) (q : n) : berezinOn (gaussianOn (fromBlocks (-C) 0 0 B)*(Y*gen (Sum.inl q)))=
    ∑ r, C q r*berezinOn (gaussianOn (fromBlocks (-C) 0 0 B)*deriv (Sum.inl r) Y) := by
  set M := fromBlocks (-C) 0 0 B
  have cen : ∀ y : Grass (n ⊕ n), gaussianOn M*y=y*gaussianOn M := fun y => (Subalgebra.mem_center_iff.mp (exp_central (form_even M)) y).symm
  have d : ∀ r, berezinOn (gaussianOn M*(Y*slopeForm M (Sum.inl r)))=-berezinOn (gaussianOn M*deriv (Sum.inl r) Y) := fun r => by
    have h := berezin_deriv (Sum.inl r) (Y*gaussianOn M)
    rw [passes_gaussian,deriv_gaussian,map_add,← cen (deriv _ _),← mul_assoc,← cen,mul_assoc] at h
    exact eq_neg_of_add_eq_zero_left h
  have g : (gen (Sum.inl q) : Grass (n ⊕ n))=-∑ r, C q r • slopeForm M (Sum.inl r) := by
    simp only [M,block_slope a,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul,← Matrix.mul_apply,s,Matrix.neg_apply,Matrix.one_apply,neg_smul,ite_smul,one_smul,zero_smul,Finset.sum_neg_distrib,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,neg_neg]
  rw [g,mul_neg,mul_neg,map_neg,Finset.mul_sum,Finset.mul_sum,map_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_smul_comm,mul_smul_comm,map_smul,d,smul_eq_mul]; ring
include a s in
lemma pair_average (p q : n) : berezinOn (gaussianOn (fromBlocks (-C) 0 0 B)*((gen (Sum.inl p)+gen (Sum.inr p))*(gen (Sum.inl q)+gen (Sum.inr q))))=
    berezinOn (gaussianOn (fromBlocks (-C) 0 0 B)*(gen (Sum.inr p)*gen (Sum.inr q)))+C q p*berezinOn (gaussianOn (fromBlocks (-C) 0 0 B)) := by
  have e : ∀ r t : n ⊕ n, deriv r (gen t : Grass (n ⊕ n))=if r=t then 1 else 0 := fun r t => by
    have := deriv_gen r t (1 : Grass (n ⊕ n)); rwa [one_mul,deriv_one,zero_mul,sub_zero] at this
  have k1 := gaussian_parts (B:=B) a s (gen (Sum.inl p)) q
  have k2 := gaussian_parts (B:=B) a s (gen (Sum.inr p)) q
  have k3 := gaussian_parts (B:=B) a s (gen (Sum.inr q)) p
  simp only [e,Sum.inl.injEq,reduceCtorEq,if_false,mul_zero,map_zero,Finset.sum_const_zero,mul_ite,mul_one,Finset.sum_ite_eq',Finset.mem_univ,if_true,apply_ite berezinOn] at k1 k2 k3
  have k4 : berezinOn (gaussianOn (fromBlocks (-C) 0 0 B)*(gen (Sum.inl p)*gen (Sum.inr q)))=0 := by
    rw [gen_swap,mul_neg,map_neg,k3,neg_zero]
  rw [add_mul,mul_add,mul_add,mul_add,mul_add,mul_add,map_add,map_add,map_add,k1,k2,k4]; ring
end

variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)
lemma field_square : onSpin (N:=N) chargeConj*onSpin chargeConj=-1 := by
  have c : chargeConj*chargeConj=-(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [chargeConj,Matrix.mul_apply,Fin.sum_univ_four]
  rw [spin_mul,c,spin_neg,spin_one]
/-- The same bilinear without the constant. -/
def plainBilinear (x : Lattice N) (u : Bool) : Grassmann N := ∑ α, ∑ β, ∑ a,
  (chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))) α β • (gluino (x,α,a) * gluino (x,β,a))
lemma six (u : Bool) : ∑ α, ∑ β, ∑ _a : Fin 3, (chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))) α β * chargeConj β α=-6 := by
  have e : ∀ α β, (chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))) α β=
      !![0,(if u then 1 else 0 : ℂ),0,0;(if u then -1 else 0 : ℂ),0,0,0;0,0,0,(if u then 0 else -1 : ℂ);0,0,(if u then 0 else 1 : ℂ),0] α β := fun α β => by
    fin_cases α <;> fin_cases β <;> cases u <;> simp [chargeConj,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;> norm_num
  simp only [e]
  cases u <;> simp [Fin.sum_univ_four,chargeConj] <;> norm_num
/-- The bilinear of `σ` integrates to the bilinear of `λ` minus six. -/
theorem fiber_bilinear : ∃ c : ℂ, c ≠ 0 ∧ ∀ (cut : Lattice N) (U : GaugeField N) (V : GaugeField (N*2)) (x : Lattice N) (u : Bool),
    fiber cut U (plainBilinear x u)=c*berezin (gaussian (onSpin chargeConj*overlap cut U)*latticeField x V (.bilinear u)) := by
  refine ⟨_,gaussian_ne (field_unit (N:=N)) charge_transpose,fun cut U V x u => ?_⟩
  set B := onSpin (N:=N) chargeConj*overlap cut U
  set M := fromBlocks (-onSpin (N:=N) chargeConj) 0 0 B
  set κ := body (partialIntegral (subst first (gaussianOn (-onSpin (N:=N) chargeConj))))
  have f : ∀ p : Component N, subst shear (subst first (gluino p))=gen (Sum.inl p)+gen (Sum.inr p) := fun p => by
    change subst shear (subst first (gen p))=_
    rw [subst_comp,subst_gen]
    simp [shear,first,fromCols_mul_fromBlocks,Matrix.one_apply]
  have t : ∀ p q : Component N, fiber cut U (gluino p*gluino q)=κ*(berezin (gaussian B*(gluino p*gluino q))+onSpin chargeConj q p*berezin (gaussian B)) := fun p q => by
    have k := berezin_change (shear_kernel cut U) shear_det (subst first (gluino p*gluino q))
    have m : subst shear (subst first (gluino p*gluino q))=(gen (Sum.inl p)+gen (Sum.inr p))*(gen (Sum.inl q)+gen (Sum.inr q)) := by
      rw [map_mul,map_mul,f,f]
    rw [fiber_apply,← k,m,pair_average charge_transpose field_square]
    have s2 : ∀ r : Component N, (gen (Sum.inr r) : Grass (Component N ⊕ Component N))=subst second (gen r) := fun r => by
      rw [subst_gen]; simp [second,Matrix.one_apply]
    have i1 := second_integral (-onSpin (N:=N) chargeConj) B (gen p*gen q)
    have i2 := second_integral (-onSpin (N:=N) chargeConj) B 1
    rw [map_one,mul_one,mul_one] at i2
    rw [s2,s2,← map_mul,i1,i2]
    change κ*berezin (gaussian B*(gluino p*gluino q))+_*(κ*berezin (gaussian B))=_
    ring
  have w := six u
  unfold plainBilinear latticeField
  dsimp only
  clear_value κ
  generalize chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))=X at w ⊢
  have six' : gaussian B*(6 • 1)=(6:ℂ) • gaussian B := by
    rw [mul_smul_comm,mul_one,← Nat.cast_smul_eq_nsmul ℂ]; norm_num
  rw [mul_sub,six']
  simp only [map_sum,map_smul,t,smul_eq_mul,mul_sub,map_sub,Finset.mul_sum,mul_smul_comm,mul_add,Finset.sum_add_distrib]
  rw [sub_eq_add_neg]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · have o : ∀ (α β : Fin 4) (a : Fin 3), onSpin (N:=N) chargeConj (x,β,a) (x,α,a)=chargeConj β α := fun α β a => by simp [onSpin]
    simp only [o]
    generalize berezin (gaussian B)=z
    replace w := congrArg (κ*z*·) w
    simp only [Finset.mul_sum] at w
    refine (Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun a _ => ?_).trans (w.trans ?_)
    · ring
    · ring
/-- The rotation by `i` changes the sign of the bilinear of `σ`. -/
lemma quarter_bilinear (x : Lattice N) (u : Bool) : subst (diagonal quarter) (plainBilinear x u)=-plainBilinear x u := by
  have g : ∀ p : Component N, subst (diagonal quarter) (gluino p)=quarter p • gluino p := fun p => by
    change subst _ (gen p)=_
    rw [subst_gen]; simp [diagonal_apply]; rfl
  unfold plainBilinear
  simp only [map_sum,map_smul,map_mul,g,smul_mul_smul_comm,smul_smul,← Finset.sum_neg_distrib,← neg_smul]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun a _ => ?_
  congr 1
  fin_cases α <;> fin_cases β <;> cases u <;> simp [chargeConj,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply,quarter,chirality]
/-- If the index is a multiple of four, the integral of the bilinear over the gluino vanishes. -/
theorem bilinear_vanishes (h : Regular U) {k : ℤ} (hk : latticeIndex cut U=4*k) (V : GaugeField (N*2)) (x : Lattice N) (u : Bool) :
    berezin (gaussian (onSpin chargeConj*overlap cut U)*latticeField x V (.bilinear u))=0 := by
  obtain ⟨c,hc,e⟩ := fiber_bilinear (N:=N)
  have r := fiber_rotation cut U h (Real.pi/2) (plainBilinear x u)
  rw [site_quarter,hk,show Complex.exp (I*((Real.pi/2:ℝ):ℂ)*(4*k))=1 by
    rw [show I*((Real.pi/2:ℝ):ℂ)*(4*k)=k*(2*Real.pi*I) by push_cast; ring]; exact Complex.exp_int_mul_two_pi_mul_I k,
    quarter_bilinear,map_neg,one_mul,e cut U V] at r
  have : c*berezin (gaussian (onSpin chargeConj*overlap cut U)*latticeField x V (.bilinear u))=0 := by linear_combination (-1/2:ℂ)*r
  exact (mul_eq_zero.mp this).resolve_left hc
end
end Paper
