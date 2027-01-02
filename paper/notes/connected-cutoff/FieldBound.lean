import PhysicalReading

/-! # Volume-independent bounds for the physical CAR insertions

Each of the two chiral matrices has two nonzero entries of modulus one.
The scalar subtraction contributes six in operator norm. The mixed word
bound keeps the order of the original factors and allows repeated sites.
-/
namespace Paper.Occupied
open YM.CF YM.CF.Fock Matrix Complex
open scoped Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
attribute [local instance] componentOrder opCStarAlgebra
variable {N : ℕ+}

/-- Unitarity bounds each of the three actual plaquette coefficients. -/
theorem fieldStrength_bound (U : GaugeField (N*2)) (x : Lattice N)
    (ρ σ : Fin 4) (a : Fin 3) : ‖fieldStrength U x ρ σ a‖ ≤ 1 := by
  have hp : pauli a ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      simp [pauli,Matrix.mul_apply,Fin.sum_univ_two]
  let g := plaquette U (fineSite x) ρ σ
  have h := (unitaryGroup (Fin 2) ℂ).mul_mem hp
    (mem_specialUnitaryGroup_iff.mp g.property).1
  have ht : ‖trace (pauli a * g.val)‖ ≤ 2 := by
    rw [trace_fin_two]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add (entry_norm_bound_of_unitary h 0 0)
      (entry_norm_bound_of_unitary h 1 1)).trans (by norm_num)
  unfold fieldStrength
  rw [norm_div,norm_mul,Complex.norm_I,mul_one]
  norm_num
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by rw [one_mul]; exact ht)

set_option maxHeartbeats 600000 in
private theorem chiral_sum (u : Bool) :
    (∑ α, ∑ β, ‖(chargeConj * ((1/2:ℂ) •
      (1 + (if u then 1 else -1 : ℂ) • gammaFive))) α β‖) = 2 := by
  let A := chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))
  have hf : chargeConj * gammaFive = realForm := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chargeConj,gammaFive,realForm,Matrix.mul_apply,Fin.sum_univ_four]
  have h (α β : Fin 4) : ‖A α β‖ =
      if (u = true ∧ ((α.val=0 ∧ β.val=1) ∨ (α.val=1 ∧ β.val=0))) ∨
        (u = false ∧ ((α.val=2 ∧ β.val=3) ∨ (α.val=3 ∧ β.val=2))) then (1:ℝ) else 0 := by
    unfold A
    rw [Matrix.mul_smul,mul_add,mul_one,Matrix.mul_smul,hf,
      Matrix.smul_apply, Matrix.add_apply,Matrix.smul_apply]
    fin_cases α <;> fin_cases β <;> cases u <;>
      norm_num [chargeConj,realForm,smul_eq_mul]
  change (∑ α, ∑ β, ‖A α β‖) = 2
  simp only [Fin.sum_univ_four,h]
  cases u <;> norm_num

variable (hg : ∀ i : Component N,
  ‖rawSource (physicalJ N) (physicalJ_skew N) (gluino i)‖ ≤ Real.sqrt 2)

include hg in
theorem raw_bilinear_bound (x : Lattice N) (U : GaugeField (N*2)) (u : Bool) :
    ‖rawSource (physicalJ N) (physicalJ_skew N) (latticeField x U (.bilinear u))‖ ≤ 18 := by
  let R := rawSource (physicalJ N) (physicalJ_skew N)
  let A := chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))
  have hp (p q : Component N) : ‖R (gluino p) * R (gluino q)‖ ≤ 2 :=
    (norm_mul_le _ _).trans ((mul_le_mul (hg p) (hg q) (norm_nonneg _)
      (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)).le)
  have hs : (∑ α, ∑ β, ∑ _a : Fin 3, ‖A α β‖ * 2) = 12 := by
    calc
      _ = (∑ α, ∑ β, ‖A α β‖) * 6 := by
        simp only [Finset.sum_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        push_cast
        ring
      _ = _ := by rw [show (∑ α, ∑ β, ‖A α β‖) = 2 from chiral_sum u]; norm_num
  simp only [latticeField,map_sub,map_sum,map_smul,map_mul,map_nsmul,map_one]
  refine (norm_sub_le _ _).trans ?_
  rw [RCLike.norm_nsmul ℂ,norm_one]
  refine le_trans (b:=12 + (6:ℕ) • (1:ℝ)) (add_le_add ?_ le_rfl) (by norm_num)
  rw [← hs]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hp _ _) (norm_nonneg _)

include hg in
theorem raw_strength_bound (x : Lattice N) (U : GaugeField (N*2)) (ρ σ α : Fin 4) :
    ‖rawSource (physicalJ N) (physicalJ_skew N) (latticeField x U (.strength ρ σ α))‖ ≤
      3 * Real.sqrt 2 := by
  simp only [latticeField,map_sum,map_smul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin 3, Real.sqrt 2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_smul]
      exact (mul_le_mul (fieldStrength_bound U x ρ σ a) (hg (x,α,a))
        (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    _ = _ := by simp [nsmul_eq_mul]

include hg in
theorem raw_field_bound (x : Lattice N) (U : GaugeField (N*2)) (l : Field) :
    ‖rawSource (physicalJ N) (physicalJ_skew N) (latticeField x U l)‖ ≤ 18 := by
  cases l with
  | bilinear u => exact raw_bilinear_bound hg x U u
  | strength ρ σ α =>
    refine (raw_strength_bound hg x U ρ σ α).trans ?_
    have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    linarith

include hg in
theorem raw_mixed_field_bound (x : Lattice N) (U : GaugeField (N*2))
    (l : Field) (Z : Matrix Field Field ℂ) :
    ‖rawSource (physicalJ N) (physicalJ_skew N)
      (∑ m, Z l m • latticeField x U m)‖ ≤ 18 * ∑ m, ‖Z l m‖ := by
  simp only [map_sum,map_smul]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_smul,mul_comm (18:ℝ)]
  exact mul_le_mul_of_nonneg_left (raw_field_bound hg x U m) (norm_nonneg _)

include hg in
/-- The order of the noncommuting insertions is unchanged. Only their
real norm bounds are multiplied in the commutative product. -/
theorem raw_column_bound (U : GaugeField (N*2)) {k : ℕ} (x : Fin k → Lattice N)
    (l : Fin k → Field) (Z : Matrix Field Field ℂ) :
    ‖rawSource (physicalJ N) (physicalJ_skew N)
      (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod‖ ≤
      ∏ j, (18 * ∑ m, ‖Z (l j) m‖) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.prod_cons,map_mul,Fin.prod_univ_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul (raw_mixed_field_bound hg (x 0) U (l 0) Z)
      (ih (fun i => x i.succ) (fun i => l i.succ)) (norm_nonneg _) (by positivity))

theorem amplitude_le_raw (cut : Lattice N) (V : GaugeField N) (hV : Regular V)
    (O : Grassmann N) :
    ‖amplitude cut V O‖ ≤ ‖rawSource (physicalJ N) (physicalJ_skew N) O‖ := by
  have hp := filled_norm (physicalP_projection cut V hV)
    (reverse_pairing (physicalJ_skew N) (physicalJ_orthogonal N)
      (physicalP_intertwines cut V hV)) (physicalJ_unitary N) (physicalJ_skew N)
  have hq := filled_norm (physicalQ_projection N)
    (reverse_pairing (physicalJ_skew N) (physicalJ_orthogonal N)
      (physicalQ_intertwines N)) (physicalJ_unitary N) (physicalJ_skew N)
  unfold amplitude
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hq,one_mul]
  refine ((acts (rawSource (physicalJ N) (physicalJ_skew N) O)).le_opNorm
    (filled (physicalP cut V) (physicalJ N))).trans ?_
  rw [hp,mul_one,acts,Matrix.l2_opNorm_toEuclideanCLM]

include hg in
theorem amplitude_column_bound (cut : Lattice N) (U : GaugeField (N*2))
    (hr : Regular (fermionLinks U)) {k : ℕ} (x : Fin k → Lattice N)
    (l : Fin k → Field) (Z : Matrix Field Field ℂ) :
    ‖amplitude cut (fermionLinks U)
      (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod‖ ≤
      ∏ j, (18 * ∑ m, ‖Z (l j) m‖) :=
  (amplitude_le_raw cut _ hr _).trans (raw_column_bound hg U x l Z)

end
end Paper.Occupied
