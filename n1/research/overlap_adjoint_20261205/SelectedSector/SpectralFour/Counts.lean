import AdjointIndex.Parity

/-! In the variable mass squared the complete product of affine Gram factors is a fourth power over the reals. -/
namespace XuGap.SpectralFour
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
open Polynomial
open MassPolynomial (pf)
local notation "d" => ModeProduct.spectrum (overlap U)

theorem injective (q t : ℝ[X]) (e : q.comp (X^2) = t.comp (X^2)) : q = t := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioc_infinite (zero_lt_one : (0:ℝ) < 1)).mono
  intro x h
  change eval x q = eval x t
  have b := congrArg (fun w : ℝ[X] => w.eval (Real.sqrt x)) e
  simpa only [eval_comp,eval_pow,eval_X,Real.sq_sqrt h.1.le] using b

include z lo even hβ

theorem squared :
    ∃ q : ℝ[X], (pf U) = q.comp (X^2) ∧
      q^4 = ∏ i, (C (d i) + C (1-d i)*X) := by
  let q : ℝ[X] := ∑ j ∈ (pf U).support, C ((pf U).coeff j) * X^(j/2)
  have e : pf U = q.comp (X^2) := by
    unfold q
    rw [sum_comp]
    refine (pf U).as_sum_support_C_mul_X_pow.trans (Finset.sum_congr rfl fun j h => ?_)
    have a : Even j := by
      by_contra v
      exact mem_support_iff.mp h (AdjointIndex.odd_coeff β U z lo even hβ j (Nat.not_even_iff_odd.mp v))
    rw [mul_comp,C_comp,pow_comp,X_comp,← pow_mul,Nat.mul_div_cancel' (even_iff_two_dvd.mp a)]
  refine ⟨q,e,injective _ _ ?_⟩
  rw [pow_comp,← e,MassPolynomial.fourth β U z even,prod_comp]
  exact Finset.prod_congr rfl fun _ _ => by rw [add_comp,C_comp,mul_comp,C_comp,X_comp]

end

/-! Translate a single affine root to zero. Its order is the full multiplicity of that Gram value, including all ties. -/
section
open Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    (x : ℝ) (h : x ≠ 1)
local notation "u" => -x / (1-x)
local notation "S" => Finset.univ.filter (fun i => d i = x)
local notation "F" => fun (i : ι) => C (d i) + C (1-d i)*X
local notation "T" => (X + C (-x / (1-x)) : ℝ[X])

include h

omit [Fintype ι] [DecidableEq ι] in
theorem linear (i : ι) :
    (F i).comp T = C ((d i - x)/(1-x)) + C (1-d i)*X := by
  have a : d i + (1-d i)*u = (d i - x)/(1-x) := by
    field_simp [sub_ne_zero.mpr (Ne.symm h)]
    ring
  rw [add_comp,C_comp,mul_comp,C_comp,X_comp,mul_add,← map_mul,← a,map_add,add_assoc,
    add_comm (C (1-d i)*X)]

theorem order :
    ((∏ i, F i).comp T).natTrailingDegree = (S).card := by
  let L := C (1-x) * (X : ℝ[X])
  have t : 1-x ≠ 0 := sub_ne_zero.mpr h.symm
  have z : C (1-x) ≠ 0 := fun e => t (C_injective (e.trans (map_zero C).symm))
  have l : L ≠ 0 := mul_ne_zero z X_ne_zero
  have a : L.natTrailingDegree = 1 := by
    rw [show L = C (1-x) * X from rfl,natTrailingDegree_mul z X_ne_zero,
      natTrailingDegree_X,natTrailingDegree_eq_zero.mpr (Or.inr (by rwa [coeff_zero_eq_eval_zero,eval_C]))]
  let Y := ∏ i ∈ (S)ᶜ, (F i).comp T
  have b : Y.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    change evalRingHom (0:ℝ) _ ≠ _
    unfold Y
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i v => ?_
    have m : d i ≠ x := fun e => Finset.mem_compl.mp v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    rw [linear d x h i]
    simpa using div_ne_zero (sub_ne_zero.mpr m) t
  have y : Y ≠ 0 := by intro e; rw [e,coeff_zero] at b; exact b rfl
  have e : ∏ i ∈ S, (F i).comp T = L^(S).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i v => by rw [linear d x h i,(Finset.mem_filter.mp v).2,
      sub_self,zero_div,map_zero,zero_add]
  rw [prod_comp,← Finset.prod_mul_prod_compl S,e,natTrailingDegree_mul (pow_ne_zero _ l) y,
    KernelOrder.order_power L l,a,natTrailingDegree_eq_zero.mpr (Or.inr b),mul_one,add_zero]

theorem multiplicity (q : ℝ[X]) (e : q^4 = ∏ i, F i) :
    4 ∣ (S).card := by
  have y := order d x h
  rw [← e,pow_comp] at y
  by_cases t : q.comp T = 0
  · rw [t,zero_pow (by decide : 4 ≠ 0),natTrailingDegree_zero] at y
    exact y ▸ dvd_zero _
  rw [KernelOrder.order_power _ t] at y
  exact ⟨_,y.symm⟩

end

/-! Each spectral set, including the endpoint one, has dimension divisible by four. Both sides of any height threshold are covered. -/
section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
open ModeProduct (spectrum weight leading)
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "v" => fun i => weight (ModeProduct.spectrum (overlap U) i)

include z lo even hβ

theorem excluding (p : ℝ → Prop) [DecidablePred p] (h : ¬ p 1) :
    4 ∣ (Finset.univ.filter (fun i => p (d i))).card := by
  obtain ⟨q,_,e⟩ := squared β U z lo even hβ
  let s := (Finset.univ.image d).filter p
  have a := Finset.sum_card_fiberwise_eq_card_filter Finset.univ s d
  have b (i) : d i ∈ s ↔ p (d i) := by simp [s]
  simp only [b] at a
  rw [← a]
  refine Finset.dvd_sum fun x hx => multiplicity d x ?_ q e
  exact fun r => h (r ▸ (Finset.mem_filter.mp hx).2)

theorem four (p : ℝ → Prop) [DecidablePred p] :
    4 ∣ (Finset.univ.filter (fun i => p (d i))).card := by
  by_cases h : p 1
  · have a := excluding β U z lo even hβ (fun x => ¬ p x) (not_not.mpr h)
    have c := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => p (d i))
    rw [Finset.card_univ] at c
    have t : Fintype.card (Slot n) = slotCount n := (Fintype.card_congr (slotOrder n)).trans (Fintype.card_fin _)
    rw [t,slotCount_eq] at c
    omega
  exact excluding β U z lo even hβ p h

end

end
end XuGap.SpectralFour
#print axioms XuGap.SpectralFour.injective
#print axioms XuGap.SpectralFour.squared
#print axioms XuGap.SpectralFour.linear
#print axioms XuGap.SpectralFour.order
#print axioms XuGap.SpectralFour.multiplicity
#print axioms XuGap.SpectralFour.excluding
#print axioms XuGap.SpectralFour.four
