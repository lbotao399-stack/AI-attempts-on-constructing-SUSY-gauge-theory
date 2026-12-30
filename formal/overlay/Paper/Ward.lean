import Paper.Vary

/-! # The exact chiral identity with contact terms -/
namespace Paper
open Matrix Complex MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
section
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- The change of `A` under the infinitesimal substitution `λ → λ + ε G λ`: each generator in turn is replaced by its image. -/
def replaced (G : Matrix n n ℂ) (A : Grass n) : Grass n := ∑ p, deriv p A * ∑ q, G p q • gen q
/-- On a generator the change is `G λ`. -/
lemma replaced_gen (G : Matrix n n ℂ) (p : n) : replaced G (gen p) = ∑ q, G p q • gen q := by
  have e : ∀ r, deriv r (gen p : Grass n)=if r=p then 1 else 0 := fun r => by
    have := deriv_gen r p (1 : Grass n); rwa [one_mul,deriv_one,zero_mul,sub_zero] at this
  unfold replaced; simp [e]
lemma form_symmetric {S : Matrix n n ℂ} (h : Sᵀ=S) : ∑ p, ∑ q, S p q • (gen p*gen q : Grass n)=0 := by
  have e : ∑ p, ∑ q, S p q • (gen p*gen q : Grass n)=-∑ p, ∑ q, S p q • (gen p*gen q : Grass n) := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [gen_swap p q,smul_neg]; congr 2
    exact (congrFun (congrFun h p) q).symm
  have : (2:ℂ) • ∑ p, ∑ q, S p q • (gen p*gen q : Grass n)=0 := by
    rw [two_smul]; nth_rw 1 [e]; exact neg_add_cancel _
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero
/-- Integration by parts for a linear substitution that preserves the action. -/
theorem substitution_identity {M G : Matrix n n ℂ} (a : Mᵀ=-M) (h : Gᵀ*M=-(M*G)) (A : Grass n) :
    trace G * berezinOn (gaussianOn M*A)=berezinOn (gaussianOn M*replaced G A) := by
  have cen : ∀ y : Grass n, gaussianOn M*y=y*gaussianOn M := fun y => by
    refine (Subalgebra.mem_center_iff.mp (?_ : gaussianOn M ∈ Subalgebra.center ℂ (Grass n)) y).symm
    unfold gaussianOn
    exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (form_even M) k) _
  let t : n → Grass n := fun p => ∑ q, G p q • gen q
  have s : ∀ p, slopeForm M p=-∑ q, M p q • gen q := fun p => by
    unfold slopeForm
    rw [Finset.smul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have : M q p=-M p q := congrFun (congrFun a p) q
    rw [this,smul_smul,← neg_smul]; congr 1; ring
  have z : ∑ p, slopeForm M p*t p=0 := by
    have k : ∑ p, slopeForm M p*t p=-∑ q, ∑ r, (Mᵀ*G) q r • (gen q*gen r : Grass n) := by
      have e : ∀ p, slopeForm M p*t p=-∑ q, ∑ r, (M p q*G p r) • (gen q*gen r : Grass n) := fun p => by
        rw [s,neg_mul,Finset.sum_mul_sum]; simp only [smul_mul_smul_comm]
      simp only [e,Finset.sum_neg_distrib,Matrix.mul_apply,transpose_apply,Finset.sum_smul]
      rw [Finset.sum_comm]
      exact congrArg _ (Finset.sum_congr rfl fun q _ => Finset.sum_comm)
    rw [k,form_symmetric,neg_zero]
    rw [transpose_mul,transpose_transpose,a,neg_mul,h]
  have d : ∀ p, deriv p (A*gaussianOn M*t p)=G p p • (A*gaussianOn M)-(A*gaussianOn M*(slopeForm M p*t p)+gaussianOn M*(deriv p A*t p)) := fun p => by
    have e : ∀ x : Grass n, deriv p (x*t p)=G p p • x-deriv p x*t p := fun x => by
      simp only [t,Finset.mul_sum,map_sum,mul_smul_comm,map_smul,deriv_gen,smul_sub,Finset.sum_sub_distrib,smul_ite,smul_zero,
        Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [e,passes_gaussian M p A,deriv_gaussian,add_mul]
    congr 2
    · noncomm_ring
    · rw [← cen,mul_assoc]
  have f := Finset.sum_eq_zero fun p (_ : p ∈ Finset.univ) => berezin_deriv p (A*gaussianOn M*t p)
  simp only [d,map_sub,map_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,map_smul,smul_eq_mul,← Finset.sum_mul,← map_sum,← Finset.mul_sum] at f
  rw [z,mul_zero,map_zero,zero_add,← cen] at f
  exact sub_eq_zero.mp f
end

variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)
/-- **The exact chiral identity.** Every insertion `A` satisfies `ν ⟨A⟩ = ⟨δA⟩`, where `δ` replaces each `λ` in `A` by
`γ₅ (1 - D) λ` and `ν` is the index. -/
theorem chiral_ward (h : Regular U) (A : Grassmann N) :
    latticeIndex cut U * berezin (gaussian (onSpin chargeConj*overlap cut U)*A)=
      berezin (gaussian (onSpin chargeConj*overlap cut U)*replaced (chiralGenerator cut U) A) := by
  have m : massive cut U 0=overlap cut U := by unfold massive; simp
  have a := massive_skew cut U h 0
  rw [m] at a
  exact substitution_identity a (generator_symmetry cut U h) A
end
end Paper
