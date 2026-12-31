import TargetReconstruction.Statements.AuxiliarySplit
import TargetReconstruction.Auxiliary.Halves

namespace TargetReconstruction.Step05
open Paper Matrix Halves
open scoped ComplexConjugate
noncomputable section
namespace MassGram
variable {N : ℕ+} {θ : Grassmann N → Grassmann N}

/-- A single site's contribution to the quadratic form. -/
def site (m : ℝ) (x : Paper.Lattice N) : Grassmann N :=
  (1/2 : ℂ) • ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin 3,
    ((m : ℂ) * chargeConj α β) • (gen (x,α,a) * gen (x,β,a))

lemma form_eq (m : ℝ) :
    Paper.form (m • onSpin (N := N) chargeConj) = ∑ x, site m x := by
  unfold Paper.form site
  rw [← Finset.smul_sum]
  apply congrArg ((1/2 : ℂ) • ·)
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun α _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single x]
  · simp [Matrix.smul_apply, onSpin, Matrix.one_apply, Complex.real_smul, mul_ite, ite_smul]
  · intro y _ hy
    simp [onSpin, Ne.symm hy]
  · simp

lemma charge_flip (α β : Fin 4) :
    conj (chargeConj α β) * ((sign β : ℂ) * sign α) = chargeConj β.rev α.rev := by
  fin_cases α <;> fin_cases β <;> norm_num [sign, chargeConj, Fin.rev]

set_option maxHeartbeats 600000 in
lemma mirror_site (h : IsMirror θ) (m : ℝ) (x : Paper.Lattice N) :
    θ (site m x) = site m (mirrorGluinoSite x) := by
  simp only [site, h.smul, mirror_sum h, h.mul, mirror_gen h, smul_mul_smul_comm, smul_smul,
    map_div₀, map_one, map_ofNat, map_mul, Complex.conj_ofReal, mul_assoc, charge_flip, reflect]
  apply congrArg ((1/2 : ℂ) • ·)
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun β => ?_
  refine Fintype.sum_equiv Fin.revPerm _ _ fun α => ?_
  rfl

open scoped Classical in
def q (m : ℝ) : Grassmann N := ∑ x : Paper.Lattice N with past x, site m x

lemma split_form (he : Even N.val) (h : IsMirror θ) (m : ℝ) :
    Paper.form (m • onSpin (N := N) chargeConj) = θ (q m) + q m := by
  classical
  rw [form_eq, q, mirror_sum h, add_comm,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ past (site (N := N) m)]
  congr 1
  symm
  apply Finset.sum_bij' (fun x _ => mirrorGluinoSite x) (fun x _ => mirrorGluinoSite x)
  · simp [exchange he]
  · simp [exchange he]
  · exact fun x _ => reflect_twice x
  · exact fun x _ => reflect_twice x
  · exact fun x _ => mirror_site h m x

lemma q_mem (m : ℝ) : q m ∈ halfSites N := by
  refine Subalgebra.sum_mem _ fun x hx => Subalgebra.smul_mem _ ?_ _
  classical
  have hp : past x := (Finset.mem_filter.mp hx).2
  exact Subalgebra.sum_mem _ fun α _ => Subalgebra.sum_mem _ fun β _ =>
    Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _
      (Subalgebra.mul_mem _ (mem_half hp α a) (mem_half hp β a)) _

lemma q_even (m : ℝ) : CliffordAlgebra.involute (q (N := N) m) = q m := by
  simp only [q, site, map_sum, map_smul, map_mul, involute_gen, neg_mul_neg]

lemma q_body (m : ℝ) : body (q (N := N) m) = 0 := by
  simp [q, site, body_gen]

lemma mirror_exp (h : IsMirror θ) (x : Grassmann N) :
    θ (grassExp x) = grassExp (θ x) := by
  have p (k : ℕ) : θ (x ^ k) = (θ x) ^ k := by
    induction k with
    | zero => rw [pow_zero, pow_zero, h.one]
    | succ k ih => rw [pow_succ, h.mul, ih, pow_succ']
  simp only [grassExp, mirror_sum h, h.smul, map_inv₀, map_natCast, p]

/-- The mass Gaussian is the product of two reflected half Gaussians. -/
lemma factor (he : Even N.val) (h : IsMirror θ) (m : ℝ) :
    gaussian (m • onSpin chargeConj) = θ (grassExp (q m)) * grassExp (q m) := by
  have e : CliffordAlgebra.involute (θ (q m)) = θ (q m) := by
    rw [mirror_involute h, q_even]
  have b := form_body (m • onSpin (N := N) chargeConj)
  rw [split_form he h, map_add, q_body, add_zero] at b
  change grassExp (Paper.form (m • onSpin chargeConj)) = _
  rw [split_form he h, Paper.exp_add (even_central e) (even_central (q_even m)) b (q_body m),
    mirror_exp h]

end MassGram

open MassGram in
theorem massGram : MassGram := by
  intro N θ m ι _ Φ he h hg
  obtain ⟨k,s,Y,hy,hΦ⟩ := hg
  let M : Grassmann N := grassExp (q m)
  have hm : M ∈ halfSites N :=
    Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (q_mem m) i) _
  have ev : CliffordAlgebra.involute M = M := by
    simp only [M, grassExp, map_sum, map_smul, map_pow, q_even]
  refine ⟨k,s,fun a i => M * Y a i, ?_, ?_⟩
  · intro a i
    obtain ⟨hy',hp⟩ := hy a i
    refine ⟨Subalgebra.mul_mem _ hm hy', ?_⟩
    unfold OfParity at hp ⊢
    rw [map_mul, ev, hp, mul_smul_comm]
  · intro i j
    dsimp only
    rw [hΦ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have c : gaussian (m • onSpin (N := N) chargeConj) ∈ Central (Component N) :=
      exp_central (form_even _)
    rw [h.mul, ← mul_assoc, ← Subalgebra.mem_center_iff.mp c (θ (Y a i)), factor he h]
    simp only [M, mul_assoc]


end
end TargetReconstruction.Step05

