import Cutoff.Region

/-! # Canonical anticommutation with the adjoint of every projected letter -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]
open YM.CF.Reed
variable (s : Finset n)

lemma think_car (i j : n) :
    antiB ((think s).term i) (star ((think s).term j)) =
      if i = j then (1:FC n) else 0 := by
  by_cases h : i ∈ s <;> by_cases k : j ∈ s
  · rw [show (think s).term i = put i from if_pos h,
      show (think s).term j = put j from if_pos k,antiB_comm]
    simpa only [antiB,eq_comm] using mixed j i
  · rw [show (think s).term i = put i from if_pos h,
      show (think s).term j = -takeF j from if_neg k,
      if_neg (show i ≠ j from fun e => k (e ▸ h)),star_neg,takeF,star_star,
      antiB,mul_neg,neg_mul,← neg_add,put_put,neg_zero]
  · rw [show (think s).term i = -takeF i from if_neg h,
      show (think s).term j = put j from if_pos k,
      if_neg (show i ≠ j from fun e => h (e.symm ▸ k)),antiB,neg_mul,mul_neg,← neg_add]
    exact (congrArg Neg.neg (take_take i j)).trans neg_zero
  · rw [show (think s).term i = -takeF i from if_neg h,
      show (think s).term j = -takeF j from if_neg k,star_neg,takeF,takeF,star_star,
      antiB,neg_mul_neg,neg_mul_neg]
    exact mixed i j

variable {l : Type*} [Fintype l] [DecidableEq l]

lemma rows_car (R : Matrix l n ℂ) (a : R * Rᴴ = 1) (i j : l) :
    antiB (nativePoly (think s) (subst R (gen i)))
      (star (nativePoly (think s) (subst R (gen j)))) =
      if i = j then (1:FC n) else 0 := by
  simp only [subst_gen,map_sum,map_smul,native_gen,star_sum,star_smul]
  rw [antiB_sum]
  simp only [antiB_sum',antiB_smul,antiB_smul',think_car,smul_ite,smul_zero,sum_ite_eq,
    mem_univ,if_true,smul_smul]
  have w := congrFun (congrFun a i) j
  rw [Matrix.mul_apply,Matrix.one_apply] at w
  simp only [conjTranspose_apply,mul_comm (R i _)] at w
  rw [← Finset.sum_smul,w,ite_smul,one_smul,zero_smul]

end Paper.CutComparison
end

/-! ## Sharp single-letter operator norm -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

attribute [local instance] opCStarAlgebra

lemma car_norm {E : Type*} [CStarAlgebra E] [Nontrivial E]
    (A : E) (z : A * A = 0) (c : A * star A + star A * A = 1) : ‖A‖ = 1 := by
  have a : A ≠ 0 := fun h => by rw [h,zero_mul,mul_zero,zero_add] at c; exact zero_ne_one c
  have e : (A * star A) * A = A := by
    have v := congrArg (· * A) c
    rwa [add_mul,mul_assoc (star A),z,mul_zero,add_zero,one_mul] at v
  have d : IsStarProjection (A * star A) :=
    ⟨show A * star A * (A * star A) = A * star A by rw [← mul_assoc,e],
     show star (A * star A) = A * star A by rw [star_mul,star_star]⟩
  have w := norm_mul_le (A * star A) A
  rw [e] at w
  have r : 1 ≤ ‖A * star A‖ := (le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.mpr a))
  have q := r.antisymm (IsStarProjection.norm_le _ d)
  rw [CStarRing.norm_self_mul_star] at q
  nlinarith [norm_nonneg A]

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree

lemma native_car (k : Lattice N) (i j : Component N) :
    antiB (nativeSource k (gen i)) (star (nativeSource k (gen j))) =
      if i = j then (1 : FC (Single N)) else 0 :=
  rows_car (Tset N) _ (native_rows_unit k).1 i j

theorem native_norm (k : Lattice N) (i : Component N) : ‖nativeSource k (gen i)‖ = 1 := by
  apply car_norm
  · rw [← map_mul,gen_sq,map_zero]
  · exact (native_car k i i).trans (if_pos rfl)

end Paper.CutComparison
end

/-! ## The exact operator norm of an arbitrary complex linear gluino source -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

attribute [local instance] opCStarAlgebra

lemma weighted_car_norm {E : Type*} [CStarAlgebra E] [Nontrivial E]
    (A : E) (z : A * A = 0) (s : ℝ) (p : 0 ≤ s)
    (c : A * star A + star A * A = (s:ℂ) • (1:E)) : ‖A‖ ^ 2 = s := by
  by_cases h : A = 0
  · rw [h,zero_mul,mul_zero,zero_add] at c
    have e := (smul_eq_zero.mp c.symm).resolve_right one_ne_zero
    rw [h,Complex.ofReal_eq_zero.mp e,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  have e : (A * star A) * A = (s:ℂ) • A := by
    have v := congrArg (· * A) c
    rwa [add_mul,mul_assoc (star A),z,mul_zero,add_zero,smul_mul_assoc,one_mul] at v
  have a : star (A * star A) * (A * star A) = (s:ℂ) • (A * star A) := by
    rw [star_mul,star_star,← mul_assoc,e,smul_mul_assoc]
  have d : ‖A * star A‖ ≠ 0 := by
    rw [CStarRing.norm_self_mul_star]
    exact mul_ne_zero (norm_ne_zero_iff.mpr h) (norm_ne_zero_iff.mpr h)
  have b := congrArg norm a
  rw [CStarRing.norm_star_mul_self,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p] at b
  rw [pow_two,← CStarRing.norm_self_mul_star]
  exact mul_right_cancel₀ d b

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree

theorem native_linear {ι : Type*} [Fintype ι] (k : Lattice N)
    (i : ι → Component N) (a : Function.Injective i) (c : ι → ℂ) :
    ‖nativeSource k (∑ j, c j • gen (i j))‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
  classical
  apply weighted_car_norm
  · rw [← map_mul]
    let x : Component N → ℂ := ∑ j, c j • Pi.single (i j) 1
    have e : (∑ j, c j • gen (i j)) = ExteriorAlgebra.ι ℂ x := by
      simp only [x,map_sum,map_smul,gen]
    rw [e,ExteriorAlgebra.ι_sq_zero,map_zero]
  · exact sum_nonneg fun _ _ => sq_nonneg _
  change antiB (nativeSource k _) (star (nativeSource k _)) = _
  rw [map_sum,star_sum,antiB_sum]
  simp only [map_smul,star_smul,antiB_sum',antiB_smul,antiB_smul',native_car,a.eq_iff,
    smul_ite,smul_zero,sum_ite_eq,mem_univ,if_true,smul_smul,Complex.ofReal_sum,Finset.sum_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  rfl

end Paper.CutComparison
end

/-! ## Pauli completeness in the original field-strength normalization -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open Paper.FermionFiber

lemma pauli_parseval (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ j, trace (pauli j * A) * star (trace (pauli j * A)) +
      trace A * star (trace A) = 2 * trace (A * star A) := by
  simp [Fin.sum_univ_three,pauli,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.star_apply]
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma field_parseval (g : SU2) :
    ∑ j, ‖trace (pauli j * g.val) / (2 * Complex.I)‖ ^ 2 =
      1 - ((trace g.val).re/2)^2 := by
  have e := pauli_parseval g.val
  rw [(unitary_su g).2,trace_one,Fintype.card_fin,Nat.cast_ofNat] at e
  have p : (∑ j, ‖trace (pauli j * g.val)‖ ^ 2) + (trace g.val).re ^ 2 = 4 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_ofNat]
    have w (z : ℂ) : (‖z‖ : ℂ)^2 = z * star z := by
      rw [← Complex.ofReal_pow,Complex.sq_norm,← Complex.mul_conj]
      rfl
    simp only [w]
    have q : star (trace g.val) = trace g.val := by
      rw [←trace_real]; exact Complex.conj_ofReal _
    rw [trace_real,pow_two]
    rw [q] at e
    exact e.trans (by norm_num)
  simp only [norm_div,norm_mul,Complex.norm_I,mul_one,show ‖(2:ℂ)‖ = 2 by norm_num,div_pow,← sum_div]
  linarith

end Paper.CutComparison
end

/-! ## The strength mark has the exact native curvature norm -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree
open Paper.FermionFiber
variable (U : GaugeField (N*2)) (x : Lattice N)
variable (k : Lattice N) (ρ σ α : Fin 4)

theorem strength_norm :
    ‖contactMark k (latticeField x U (.strength ρ σ α))‖ ^ 2 =
      1 - ((trace (plaquette U (fineSite x) ρ σ).val).re/2)^2 := by
  have e : Function.Injective (fun c : Fin 3 => ((x,α,c) : Component N)) :=
    fun _ _ eq => congrArg (fun i : Component N => i.2.2) eq
  rw [mark_strength,latticeField]
  exact (native_linear k _ e (fieldStrength U x ρ σ)).trans (field_parseval _)

theorem strength_curvature :
    ‖contactMark k (latticeField x U (.strength ρ σ α))‖ =
      ‖SU.group.curvature (toE (plaquette U (fineSite x) ρ σ))‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),strength_norm,color_size]
  change _ = 2 * (1 - (trace (plaquette U (fineSite x) ρ σ).val).re / ((2:ℕ):ℝ)) - _
  change _ = _ - (1 - (trace (plaquette U (fineSite x) ρ σ).val).re / ((2:ℕ):ℝ)) ^ 2
  push_cast
  ring

lemma strength_le :
    ‖contactMark k (latticeField x U (.strength ρ σ α))‖ ≤ 1 := by
  have e := strength_norm U x k ρ σ α
  exact le_of_sq_le_sq (by rw [e,one_pow]; exact sub_le_self _ (sq_nonneg _)) zero_le_one

lemma strength_small {t : ℝ} (a : 0 ≤ t) (p : U ∈ hard N t) :
    ‖contactMark k (latticeField x U (.strength ρ σ α))‖ ≤ t := by
  have d : size (plaquette U (fineSite x) ρ σ) ≤ t := by
    rcases lt_trichotomy ρ σ with h|h|h
    · exact (hard_iff ..).mp p _ _ _ h
    · subst σ
      simpa [plaquette,size] using a
    rw [plaquette_flip,size_inv]
    exact (hard_iff ..).mp p _ _ _ h
  apply le_trans _ d
  apply le_of_sq_le_sq _ (show 0 ≤ size _ from norm_nonneg _)
  rw [strength_norm,size_square]
  nlinarith [sq_nonneg ((trace (plaquette U (fineSite x) ρ σ).val).re - 2)]

end Paper.CutComparison
end
