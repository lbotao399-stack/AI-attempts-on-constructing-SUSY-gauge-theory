import WardInterpolation.Spanning

/-! Dual probes are smooth solutions of the free equations in radial
gauge. Only the definition of the classical quotient requires smoothness. -/

noncomputable section
namespace WardWeights
open LatticeGap MassLift LatticeGap.FilledWeightSevenHalves Module
open scoped BigOperators ContDiff
set_option maxHeartbeats 850000
set_option maxRecDepth 4500

/-- An oriented two-form in the first colour. -/
def blade (p : Plane) : Curv := fun μ ν a =>
  (if (μ,ν) = p.val ∧ a = 0 then 1 else 0) - (if (ν,μ) = p.val ∧ a = 0 then 1 else 0)

theorem blade_flip (p : Plane) (μ ν : Fin 4) (a : Fin 3) :
    blade p ν μ a = - blade p μ ν a := by
  unfold blade
  rw [neg_sub]

def probe (q : CurrentIndex) : Smooth where
  A := fun ν => slope (blade q.1) ν
  A_smooth _ := ContinuousLinearMap.contDiff _
  size := 1
  ψ _ α _ _ := if α = q.2 then 1 else 0
  ψ_smooth _ _ := contDiff_const

theorem probe_free (q : CurrentIndex) : (probe q).Free where
  radial x a := by
    simp only [probe, slope_apply, Finset.mul_sum]
    suffices h : (∑ μ, ∑ ν, x μ * (x ν * (2:ℝ)⁻¹ * blade q.1 ν μ a)) =
        - ∑ μ, ∑ ν, x μ * (x ν * (2:ℝ)⁻¹ * blade q.1 ν μ a) by linarith
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [blade_flip q.1 ν μ]
    ring
  maxwell ν x := by
    simp only [probe, slope_partial]
    simp [partialD]
  dirac k α x := by simp [probe, partialD]

theorem read_curvature (q : CurrentIndex) (μ ν : Fin 4) (a : Fin 3) :
    (probe q).curvature μ ν 0 a = (blade q.1 μ ν a : ℂ) := by
  have p (i : Fin 4) : (probe q).pot i 0 = 0 := by
    ext b
    simp [Smooth.pot, probe]
  rw [Smooth.curvature, partial_pot, partial_pot, p, p]
  simp only [probe, slope_partial, Pi.add_apply, Pi.sub_apply]
  have h : cross 0 0 = 0 := by ext i; fin_cases i <;> simp [cross]
  rw [h, Pi.zero_apply, add_zero]
  change (((2:ℝ)⁻¹ * blade q.1 μ ν a : ℝ) : ℂ) -
    (((2:ℝ)⁻¹ * blade q.1 ν μ a : ℝ) : ℂ) = _
  rw [blade_flip q.1 μ ν]
  push_cast
  ring

theorem read_plane (q : CurrentIndex) (p : Plane) (a : Fin 3) :
    (probe q).factor (.curv [] p.val.1 p.val.2, a) =
      if p = q.1 ∧ a = 0 then 1 else 0 := by
  change algebraMap ℂ (Smooth.Grassmann 1) ((probe q).curvature p.val.1 p.val.2 0 a) = _
  have hn : (p.val.2, p.val.1) ≠ q.1.val := by
    intro he
    have h := q.1.property
    rw [← he] at h
    exact (lt_asymm p.property) h
  rw [read_curvature, blade]
  simp only [Prod.mk.eta, Subtype.val_inj, hn, false_and, if_false, sub_zero]
  split_ifs <;> simp

def theta : Smooth.Grassmann 1 := ExteriorAlgebra.ι ℂ (fun _ : Fin 1 => (1 : ℂ))

theorem read_spin (q : CurrentIndex) (α : Fin 4) (a : Fin 3) :
    (probe q).factor (.gluino [] α, a) = if α = q.2 then theta else 0 := by
  change ExteriorAlgebra.ι ℂ (fun _ : Fin 1 => if α = q.2 then (1 : ℂ) else 0) = _
  split_ifs
  · rfl
  · exact map_zero (ExteriorAlgebra.ι ℂ : (Fin 1 → ℂ) →ₗ[ℂ] _)

theorem eval_current (q r : CurrentIndex) :
    (probe q).value (currentRaw r) = if r = q then theta else 0 := by
  simp only [currentRaw, pairRaw, word, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, map_sum, map_mul, Smooth.value, FreeAlgebra.lift_ι_apply,
    read_plane, read_spin]
  rw [Finset.sum_eq_single 0]
  · by_cases hp : r.1 = q.1 <;> by_cases hs : r.2 = q.2 <;> simp [Prod.ext_iff, hp, hs]
  · intro a _ ha
    simp [ha]
  · simp

theorem eval_pair (q : CurrentIndex) (α β : Fin 4) :
    (probe q).value (singletRaw α β) = 0 := by
  simp only [singletRaw, word, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, map_sum, map_mul, Smooth.value, FreeAlgebra.lift_ι_apply, read_spin]
  apply Finset.sum_eq_zero
  intro a _
  split_ifs <;> simp [theta, ExteriorAlgebra.ι_sq_zero]

def read (q : CurrentIndex) : Label →ₗ[ℂ] ℂ :=
  (LinearMap.proj (0 : Fin 1)).comp
    (ExteriorAlgebra.ιInv.comp ((probe q).eval.comp labels.subtype))

theorem read_old (q : CurrentIndex) (x : Third) : read q x.val = 0 := by
  have h : pairSpan ≤ LinearMap.ker ((read q).comp (Label.dim 6).subtype) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    change ExteriorAlgebra.ιInv ((probe q).eval
      (classicalZero.mkQ (singletRaw p.val.1 p.val.2))) (0 : Fin 1) = 0
    rw [Smooth.eval, Submodule.mkQ_apply, Submodule.liftQ_apply]
    change ExteriorAlgebra.ιInv ((probe q).value (singletRaw p.val.1 p.val.2)) (0 : Fin 1) = 0
    simp only [eval_pair, map_zero, Pi.zero_apply]
  exact h (show x ∈ pairSpan by rw [spin_span]; trivial)

theorem read_new (q r : CurrentIndex) :
    read q (currentLabel r) = if r = q then 1 else 0 := by
  change ExteriorAlgebra.ιInv ((probe q).eval (classicalZero.mkQ (currentRaw r))) (0 : Fin 1) = _
  rw [Smooth.eval, Submodule.mkQ_apply, Submodule.liftQ_apply]
  change ExteriorAlgebra.ιInv ((probe q).value (currentRaw r)) (0 : Fin 1) = _
  rw [eval_current]
  split_ifs
  · exact congrFun (ExteriorAlgebra.ι_leftInverse (R := ℂ) (M := Fin 1 → ℂ)
      (fun _ : Fin 1 => (1 : ℂ))) (0 : Fin 1)
  · simp only [map_zero, Pi.zero_apply]

theorem read_assemble (q : CurrentIndex) (z : Coeffs) : read q (assemble z) = z.2 q := by
  rw [assemble_apply, map_add, read_old, zero_add, map_sum, Finset.sum_eq_single q]
  · rw [map_smul, read_new, if_pos rfl, smul_eq_mul, mul_one]
  · intro r _ hr
    rw [map_smul, read_new, if_neg hr, smul_zero]
  · simp

theorem assemble_injective : Function.Injective assemble := by
  intro z w h
  have he : z.2 = w.2 := by
    funext q
    rw [← read_assemble, h, read_assemble]
  rw [assemble_apply, assemble_apply, he] at h
  exact Prod.ext (Subtype.ext (add_right_cancel h)) he

/-- All lower labels and exactly 24 new coefficients. -/
def coordinates : Coeffs ≃ₗ[ℂ] ↥(Label.dim 7) :=
  LinearEquiv.ofBijective (assemble.codRestrict _ assemble_mem) <| by
    constructor
    · exact fun _ _ e => assemble_injective (congrArg Subtype.val e)
    · intro V
      obtain ⟨z, hz⟩ := assemble_onto V.val V.property
      exact ⟨z, Subtype.ext hz⟩

theorem current_count : Fintype.card CurrentIndex = 24 := by
  rw [Fintype.card_prod, show Fintype.card Plane = 6 from spin_count, Fintype.card_fin]

theorem thirty : finrank ℂ ↥(Label.dim 7) = 30 := by
  rw [← coordinates.finrank_eq, finrank_prod, six, finrank_pi, current_count]

end WardWeights
end
