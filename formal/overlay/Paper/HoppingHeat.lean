import Paper.PeriodicHeat
import Paper.GluinoGap

/-! # Heat bound for the adjoint hopping operator

Dominate each power by a scalar periodic walk before passing to
the exponential series. Unitary transport includes each seam sign. -/

namespace Paper.LowModes
open Matrix YM.CF YM.CF.Lat MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
attribute [local instance] opCStarAlgebra
noncomputable section

section
variable {n : Type} [Fintype n] [DecidableEq n]
variable {k : Type} [Fintype k]

theorem spectral_diag (U : UNI n) (d : n → ℝ) (i : n) :
    ((spectral U d) i i).re = ∑ j, ‖U.val i j‖^2 * d j := by
  rw [spectral,twist_formula,Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    mul_right_comm,← starRingEnd_apply,Complex.mul_conj,← Complex.ofReal_mul,
    Complex.ofReal_re,Complex.sq_norm]

theorem exp_moments (x w : k → ℝ) (u : ℝ) :
    HasSum (fun r : ℕ => (∑ i, w i*x i^r)*(u^r/(r.factorial:ℝ)))
      (∑ i, w i * Real.exp (x i * u)) := by
  have h (i : k) : HasSum (fun r : ℕ => w i*x i^r*(u^r/(r.factorial:ℝ)))
      (w i * Real.exp (x i*u)) := by
    rw [Real.exp_eq_exp_ℝ]
    convert (NormedSpace.expSeries_div_hasSum_exp (x i*u)).mul_left (w i) using 1 <;> try rfl
    funext r
    rw [mul_pow]
    ring
  simp_rw [Finset.sum_mul]
  exact hasSum_sum (fun i _ => h i)

omit [DecidableEq n] in
theorem exp_domination (d w : n → ℝ) (e v : k → ℝ)
    (p : ∀ r : ℕ, ∑ i, w i*d i^r ≤ ∑ j, v j*e j^r) (a : ℝ) {u : ℝ} (hu : 0 < u) :
    ∑ i, w i*Real.exp ((d i-a)*u) ≤ ∑ j, v j*Real.exp ((e j-a)*u) := by
  have h := hasSum_le (fun r => mul_le_mul_of_nonneg_right (p r) (by positivity))
    (exp_moments d w u) (exp_moments e v u)
  simp only [sub_mul,Real.exp_sub,← mul_div_assoc,← Finset.sum_div]
  exact div_le_div_of_nonneg_right h (Real.exp_pos _).le
end

section
variable {N : ℕ+}

/-- The sum of the symmetrized, signed color transports. -/
def hoppingSum (cut : Lattice N) (U : GaugeField N) : FieldOp N :=
  ∑ i, (1/2:ℝ) • (hopping cut U i + star (hopping cut U i))

theorem backward (cut : Lattice N) (U : GaugeField N) (v : Component N → ℂ)
    (i s : Fin 4) (x : Lattice N) :
    ‖spinPart (star (hopping cut U i) *ᵥ v) s x‖ = ‖spinPart v s (x-unitStep i)‖ := by
  have g : hopping cut U i * star (hopping cut U i) = 1 := by
    rw [← shift_is]
    exact ((YM.CF.Lat.frame adjointHom U cut).shiftU i).2
  have t := hopping_apply cut U (star (hopping cut U i) *ᵥ v) i s (x-unitStep i)
  rw [mulVec_mulVec,g,one_mulVec,sub_add_cancel] at t
  rw [t,LinearIsometryEquiv.norm_map]

theorem one_step (cut : Lattice N) (U : GaugeField N) (v : Component N → ℂ)
    (s : Fin 4) (x : Lattice N) :
    ‖spinPart (hoppingSum cut U *ᵥ v) s x‖ ≤
      ∑ i, (1/2:ℝ)*(‖spinPart v s (x+unitStep i)‖+‖spinPart v s (x-unitStep i)‖) := by
  have t : spinPart (hoppingSum cut U *ᵥ v) s x = ∑ i, (1/2:ℝ) •
      (spinPart (hopping cut U i *ᵥ v) s x + spinPart (star (hopping cut U i) *ᵥ v) s x) := by
    ext j
    simp only [hoppingSum,sum_mulVec,smul_mulVec,add_mulVec,spinPart,WithLp.ofLp_sum,
      WithLp.ofLp_toLp,Finset.sum_apply,Pi.smul_apply,Pi.add_apply,WithLp.ofLp_smul,
      WithLp.ofLp_add]
  rw [t]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by norm_num)
  rw [hopping_apply,LinearIsometryEquiv.norm_map,backward]

theorem return_bound (cut : Lattice N) (U : GaugeField N) (n : ℕ) (q : Component N) :
    ‖(hoppingSum cut U ^ n) q q‖ ≤ walk n (0 : Lattice N) := by
  let v : Component N → ℂ := Pi.single q 1
  have a (r : ℕ) (x : Lattice N) :
      ‖spinPart ((hoppingSum cut U ^ r) *ᵥ v) q.2.1 x‖ ≤ walk r (x-q.1) := by
    induction r generalizing x with
    | zero =>
      rw [pow_zero,one_mulVec,walk_start]
      simp only [sub_eq_zero]
      split
      next h =>
        subst x
        have t : spinPart v q.2.1 q.1 = PiLp.single 2 q.2.2 1 := by
          ext j
          simp [spinPart,v,Pi.single_apply,PiLp.single_apply,Prod.ext_iff]
        rw [t,PiLp.norm_single,norm_one]
      next h =>
        have t : spinPart v q.2.1 x = 0 := by
          ext j
          simp [spinPart,v,Prod.ext_iff,h]
        rw [t,norm_zero]
    | succ r ih =>
      rw [pow_succ',← mulVec_mulVec, walk_step]
      refine (one_step cut U _ _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [show x-q.1+unitStep i=x+unitStep i-q.1 by abel,
        show x-q.1-unitStep i=x-unitStep i-q.1 by abel]
      exact mul_le_mul_of_nonneg_left (add_le_add (ih _) (ih _)) (by norm_num)
  have b := (PiLp.norm_apply_le _ q.2.2).trans (a n q.1)
  rw [sub_self] at b
  unfold v at b
  rw [mulVec_single_one] at b
  exact b

theorem hopping_heat (cut : Lattice N) (U : GaugeField N)
    (V : UNI (Component N)) (d : Component N → ℝ) (a : hoppingSum cut U = spectral V d)
    (i : Component N) {u : ℝ} (hu : 0 < u) :
    ∑ j, ‖V.val i j‖^2 * Real.exp (-(4+1/(N.val:ℝ)^2-d j) * u) ≤ 9/(Real.exp 1*u^2) := by
  have h (r : ℕ) : ∑ j, ‖V.val i j‖^2*d j^r ≤
      ∑ k : Lattice N, ((N.val:ℝ)^4)⁻¹ * frequency k^r := by
    have t := (Complex.re_le_norm _).trans (return_bound cut U r i)
    rw [a,spectral_pow,spectral_diag,walk_return] at t
    rw [← Finset.mul_sum,inv_mul_eq_div]
    exact t
  simp only [neg_sub]
  refine (exp_domination _ _ _ _ h (4+1/(N.val:ℝ)^2) hu).trans ?_
  rw [← Finset.mul_sum,inv_mul_eq_div]
  exact scalar_heat hu

theorem covariant_heat (cut : Lattice N) (U : GaugeField N) :
    ∃ (V : UNI (Component N)) (l : Component N → ℝ), (∀ j, 0 < l j) ∧
      (∑ i, (1-(1/2:ℝ) • (hopping cut U i+star (hopping cut U i)))) +
        (1/(N.val:ℝ)^2) • (1 : FieldOp N) = spectral V l ∧
      ∀ i, ∀ u : ℝ, 0 < u → ∑ j, ‖V.val i j‖^2 * Real.exp (-l j * u) ≤
        9 / (Real.exp 1 * u^2) := by
  have np : 0 < (N.val:ℝ) := by exact_mod_cast N.property
  have sa : IsSelfAdjoint (hoppingSum cut U) := by
    rw [isSelfAdjoint_iff,hoppingSum,star_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [star_smul,star_trivial,star_add,star_star,add_comm])
  obtain ⟨V,d,a⟩ := spectral_exists _ sa
  have lap : (∑ i, (1-(1/2:ℝ) • (hopping cut U i+star (hopping cut U i)))) =
      spectral V ((4:ℝ) • (1 : Component N → ℝ)-d) := by
    rw [Finset.sum_sub_distrib,← spectral_sub,← spectral_smul,spectral_one,← a]
    congr 1
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul ℝ 4 _).symm
  have p : 0 ≤ (∑ i, (1-(1/2:ℝ) • (hopping cut U i+star (hopping cut U i)))) := by
    simp_rw [← shift_is]
    exact Finset.sum_nonneg (fun i _ => (YM.CF.Lat.frame adjointHom U cut).lap_nonneg i)
  rw [lap,← spectral_zero V,spectral_le] at p
  refine ⟨V,fun j => 4+1/(N.val:ℝ)^2-d j,fun j => ?_,?_,
    fun i u h => hopping_heat cut U V d a i h⟩
  · have b := p j
    simp only [Pi.zero_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one] at b
    linarith [show 0 < 1/(N.val:ℝ)^2 by positivity]
  rw [lap,← spectral_one V, spectral_smul,spectral_add]
  congr 1
  ext j
  simp
  ring
end

end
end Paper.LowModes
