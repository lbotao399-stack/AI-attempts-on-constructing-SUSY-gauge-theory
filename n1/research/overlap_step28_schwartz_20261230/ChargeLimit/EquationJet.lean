import ChargeLimit.EquationMass

/-! The product rule on every Grassmann coefficient, including on the
boundary of the support. No inverse of a fermion matrix is used. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

variable (r : Bool) (cut : Lattice N) (w : Weight N) (e : Edge N) (a : Fin 3)
variable {O : GaugeField (N*2) → Grassmann N}

def markDiff (O : Mark N) : Mark N := diff r (spot r e) a O

def jet (O : Mark N) (U : GaugeField (N*2)) :=
  raw cut w (markDiff r e a O) U + loaded r cut w e a O U

variable {w} (hw : Smooth fun U => (w.density U : ℂ))

include hw in
lemma jet_tame (h : Smooth O) : Tame (jet r cut w e a O) :=
  (raw_tame cut w (diff_tame h _ _ _)).add (loaded_tame r cut e a hw h.tame)

include hw in
lemma raw_flat (h : Tame O) {U : GaugeField (N*2)} (hu : w.density U = 0) :
    Slope (fun t => raw cut w O (flow r e a t U)) 0 := by
  intro φ
  obtain ⟨_,C,hC⟩ := ((tame_gaussian (masked_entry (form_continuous cut))).mul h) φ
  have d := weight_deriv r e a hw U
  rw [weight_zero r e a hw hu,hasDerivAt_iff_isLittleO] at d
  rw [map_zero,hasDerivAt_iff_isLittleO]
  have z : raw cut w O U = 0 := by simp [raw,weight,hu]
  simp only [flow_zero,hu,z,map_zero,ofReal_zero,sub_zero,smul_zero] at d ⊢
  refine (Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun t => ?_)).trans_isLittleO d
  rw [raw_eq,map_smul,smul_eq_mul,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

include hw in
theorem raw_slope (h : Smooth O) (U : GaugeField (N*2)) :
    Slope (fun t => raw cut w O (flow r e a t U)) (jet r cut w e a O U) := by
  by_cases hu : w.density U = 0
  · apply (raw_flat r cut e a hw h.tame hu).eq
    simp [jet,raw,loaded,weight,hu]
  have s := slope_gaussian (M:=fun t => pairForm cut (flow r e a t U))
    (M':=kernel r cut e a U) (kernel_entry r cut e a hu)
  have m : Slope (fun t => O (flow r e a t U)) (markDiff r e a O U) :=
    diff_slope h _ _ _ _
  apply ((s.mul m).smul (weight_deriv r e a hw U)).eq
  rw [flow_zero,jet,loaded,raw,raw,weight,weight,force,← undivided r e a hw,
    mul_add,mul_smul_comm,mul_one,mul_add,mul_smul_comm,mul_smul,smul_add,smul_add,
    mul_assoc (gaussianOn _) (form _),form_commute]
  abel

end ChargeLimit.Equation
