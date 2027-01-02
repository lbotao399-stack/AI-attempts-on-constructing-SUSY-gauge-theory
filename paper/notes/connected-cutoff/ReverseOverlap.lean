import YM.RG.Push
import KernelDensity

/-! # Overlap of two gauge densities under one RG step

Both densities use the same Markov kernel. At a coarse field V write
A and B for their pushes. The integral of min(B p, A q) against the
kernel at V is A B times the overlap of the two conditional densities
whenever A B is positive. The crossed products also make sense at zero.
-/
namespace Paper.Occupied
open YM YM.Lattice YM.Wilson MeasureTheory
noncomputable section

private theorem reverse_min_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p q : X → ℝ} (hp : Integrable p μ) (hq : Integrable q μ) :
    Integrable (fun U => min (p U) (q U)) μ :=
  hp.inf hq

variable {G : Gauge} {c f : Side} {T : RG.StepData c f} {β : ℝ}
    {p q : Config G f → ℝ}
    (ht : T.IsKernel β G) (hp : Integrable p (prior G f)) (hq : Integrable q (prior G f))
    (hp0 : ∀ᵐ U ∂prior G f, 0 ≤ p U) (hq0 : ∀ᵐ U ∂prior G f, 0 ≤ q U)
include ht hp hq hp0 hq0

/-- A lower bound for the conditional overlap gives a pointwise lower
bound on the pushed common mass. No positive lower bound on A or B is needed. -/
theorem reverse_overlap_slice (V : Config G c) {a : ℝ}
    (hrev : a * (T.push β p V * T.push β q V) ≤
      T.push β (fun U => min (p U * T.push β q V) (q U * T.push β p V)) V) :
    a * min (T.push β p V) (T.push β q V) ≤
      T.push β (fun U => min (p U) (q U)) V := by
  let A := T.push β p V
  let B := T.push β q V
  have pos (r : Config G f → ℝ) (hr : ∀ᵐ U ∂prior G f, 0 ≤ r U) :
      0 ≤ T.push β r V := by
    unfold RG.StepData.push
    exact integral_nonneg_of_ae (hr.mono fun U hu => mul_nonneg (ht.positive U V) hu)
  change a * min A B ≤ _
  by_cases h : 0 < max A B
  · have hcross := reverse_min_integrable (hp.mul_const B) (hq.mul_const A)
    have hm := reverse_min_integrable hp hq
    apply le_of_mul_le_mul_right _ h
    rw [mul_assoc, min_mul_max]
    refine hrev.trans ?_
    change T.push β (fun U => min (p U * B) (q U * A)) V ≤
      T.push β (fun U => min (p U) (q U)) V * max A B
    unfold RG.StepData.push
    rw [← integral_mul_const]
    refine integral_mono_ae (RG.StepData.push_slice ht V _ hcross)
      ((RG.StepData.push_slice ht V _ hm).mul_const _) ?_
    filter_upwards [hp0, hq0] with U hu hv
    change T.density β U V * min (p U * B) (q U * A) ≤
      T.density β U V * min (p U) (q U) * max A B
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (ht.positive U V)
    rcases le_total (p U) (q U) with hle | hle
    · rw [min_eq_left hle]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (le_max_right A B) hu)
    · rw [min_eq_right hle]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (le_max_left A B) hv)
  · have hz : min A B = 0 := le_antisymm
      ((min_le_left A B).trans ((le_max_left A B).trans (not_lt.mp h)))
      (le_min (pos p hp0) (pos q hq0))
    rw [hz, mul_zero]
    exact pos _ ((hp0.and hq0).mono fun U hu => le_min hu.1 hu.2)

/-- Allows the conditional overlap bound to vary with the retained field.
Only its integral against the common coarse mass enters the estimate. -/
theorem reverse_overlap_weighted (a : Config G c → ℝ)
    (ha : Integrable (fun V => a V * min (T.push β p V) (T.push β q V)) (prior G c))
    (hrev : ∀ᵐ V ∂prior G c, a V * (T.push β p V * T.push β q V) ≤
      T.push β (fun U => min (p U * T.push β q V) (q U * T.push β p V)) V) :
    (∫ V, a V * min (T.push β p V) (T.push β q V) ∂prior G c) ≤
      ∫ U, min (p U) (q U) ∂prior G f := by
  have hm := reverse_min_integrable hp hq
  rw [← RG.StepData.push_integral ht _ hm]
  exact integral_mono_ae ha (RG.StepData.push_integrable ht _ hm)
    (hrev.mono fun V hV => reverse_overlap_slice ht hp hq hp0 hq0 V hV)

/-- Constant-factor recursion, also for unnormalized inputs. -/
theorem reverse_overlap_step {a : ℝ}
    (hrev : ∀ᵐ V ∂prior G c, a * (T.push β p V * T.push β q V) ≤
      T.push β (fun U => min (p U * T.push β q V) (q U * T.push β p V)) V) :
    a * (∫ V, min (T.push β p V) (T.push β q V) ∂prior G c) ≤
      ∫ U, min (p U) (q U) ∂prior G f := by
  rw [← integral_const_mul]
  exact reverse_overlap_weighted ht hp hq hp0 hq0 (fun _ => a)
    ((reverse_min_integrable (RG.StepData.push_integrable ht _ hp)
      (RG.StepData.push_integrable ht _ hq)).const_mul a) hrev

/-- A terminal coarse overlap from the actual noise bound. Only the
coarse number of edges appears in this factor. -/
theorem push_overlap_lower {b : ℝ} (hb : |β * T.kernel.penalty| ≤ b) :
    Real.exp (-(b*2*Fintype.card (Edge (Site c)))) *
        min (∫ U, p U ∂prior G f) (∫ U, q U ∂prior G f) ≤
      ∫ V, min (T.push β p V) (T.push β q V) ∂prior G c := by
  let L := Real.exp (-(b*2*Fintype.card (Edge (Site c))))
  have hL (r : Config G f → ℝ) (hr : Integrable r (prior G f))
      (hr0 : ∀ᵐ U ∂prior G f, 0 ≤ r U) (V : Config G c) :
      L * (∫ U, r U ∂prior G f) ≤ T.push β r V := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hr.const_mul L) (RG.StepData.push_slice ht V _ hr) ?_
    exact hr0.mono fun U hu => mul_le_mul_of_nonneg_right
      (density_bounds_of_kernel T hb (gauge_price_bound G) ht U V).1 hu
  let M := min (∫ U, p U ∂prior G f) (∫ U, q U ∂prior G f)
  calc
    _ = ∫ _V : Config G c, L * M ∂prior G c := by
      rw [integral_const, probReal_univ, one_smul]
    _ ≤ _ := by
      refine integral_mono (integrable_const (L * M))
        (reverse_min_integrable (RG.StepData.push_integrable ht _ hp)
          (RG.StepData.push_integrable ht _ hq)) fun V => ?_
      exact le_min
        ((mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le).trans (hL p hp hp0 V))
        ((mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le).trans (hL q hq hq0 V))

end
end Paper.Occupied
