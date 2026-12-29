import XuGap.Sprint21LocalizedNorm
import XuGap.ShellSplit

/-!
# Registration of energy cuts and the common shell test

The vector-measure law and subtraction on representatives already force
the global and fiber cuts to agree. This determines the action of sharp
energy projections directly on the registered sections. The dyadic split is supplied from
the original directional primitive and translated shell data.
-/

noncomputable section
namespace XuGap.Sprint21
open MeasureTheory Filter Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι κ : Type} {Λ : Type*} [MeasurableSpace Λ]
variable {J : JointSpectrum H} {μ : Measure Λ} {F : Λ → Fiber ι κ}

theorem read_zero (S : JointSpectrum H) (x : H) {B : Set FourMomentum}
    (hB : MeasurableSet B) {g : FourMomentum → ℂ} (hg : BoundedSymbol g)
    (value : ∀ p, ‖g p‖^2 = B.indicator (fun _ => (1:ℝ)) p) :
    S.read g x = 0 ↔ S.μ x B = 0 := by
  letI := S.finite x
  have h := S.square hg x
  rw [funext value,integral_indicator hB,setIntegral_const,smul_eq_mul,mul_one] at h
  rw [← measureReal_eq_zero_iff, ← h, sq_eq_zero_iff,norm_eq_zero]

theorem cut_zero_iff (S : JointSpectrum H) (e : ℝ) (v : H) :
    S.cut e v = 0 ↔ S.μ v {p | p.1 ≤ e} = 0 := by
  apply read_zero S v (measurableSet_le measurable_fst measurable_const) (energySymbol_bounded e)
  intro p
  by_cases h : p.1 ≤ e <;> simp [energySymbol,indicator,h]

theorem cut_fixed_iff (S : JointSpectrum H) (e : ℝ) (v : H) :
    S.cut e v = v ↔ S.μ v {p | e < p.1} = 0 := by
  have h1 : BoundedSymbol (fun _ => 1) := ⟨measurable_const,1,by simp⟩
  have hg : BoundedSymbol (fun p => energySymbol e p - 1) := by
    refine ⟨(energySymbol_bounded e).1.sub measurable_const,2,fun p => ?_⟩
    exact (norm_sub_le _ _).trans ((add_le_add (energySymbol_unit e p)
      (le_of_eq (norm_one (α := ℂ)))).trans (by norm_num))
  rw [← sub_eq_zero]
  have h := read_zero S v (B := {p | e < p.1})
    (measurableSet_lt measurable_const measurable_fst) hg
  rw [S.sub (energySymbol_bounded e) h1, S.one,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply] at h
  apply h
  intro p
  rcases le_or_gt p.1 e with hp | hp
  · simp [energySymbol,indicator,hp,not_lt.mpr hp]
  · simp [energySymbol,indicator,hp,not_le.mpr hp]

/-- Additivity is required only up to null sets for each pair. -/
def Subtractive (r : Disintegration J μ F) : Prop :=
  ∀ v w : H, ∀ᵐ t ∂μ, r.sections (v-w) t = r.sections v t - r.sections w t

theorem cut_action {r : Disintegration J μ F} (sub : Subtractive r) (e : ℝ) :
    Acts r (J.cut e) (fun t => (F t).J.cut e) := by
  intro v
  have hy := ((cut_fixed_iff J e (J.cut e v)).mp ((J.cut_band e).idem v))
  have hz := (cut_zero_iff J e (v - J.cut e v)).mp
    (by rw [map_sub,(J.cut_band e).idem,sub_self])
  have a := (r.null_iff _ (measurableSet_lt measurable_const measurable_fst)).mp hy
  have b := (r.null_iff _ (measurableSet_le measurable_fst measurable_const)).mp hz
  filter_upwards [a,b,sub v (J.cut e v)] with t ha hb heq
  have hf := (cut_fixed_iff (F t).J e _).mpr ha
  have h0 := (cut_zero_iff (F t).J e _).mpr hb
  rw [heq,map_sub,hf,sub_eq_zero] at h0
  exact h0.symm

variable [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]

/-- Orbit-level data for one fiber. The low-pass and shell constant may
vary provided their two interpolation costs share a common upper bound. -/
structure OrbitInputs (f : Fiber ι κ) (e : ℝ) (c : Costs) : Prop where
  shells : ∃ (p : LowPass) (K : ℝ), 0 ≤ K ∧ max (8/7*K) (4*p.moment) ≤ c.S ∧
    ∀ E, 0 < E → E ≤ e → ∀ i, Nonempty (ShellControl p (f.D i E) (magnitude f.G E) E K)
  tests : Tests f.D f.G e c.C c.m c.K
  cyclic : Dense (↑(Submodule.span ℂ (range f.word)) : Set f.H)
  ward : Nonempty (ResolvedWard volume f.translate f.Ω f.word
    (f.J.cut (e/4)) (f.J.cut (e/2)) (f.J.HP (e/4)) (fun i => f.D i (e/2)))
  normalized : ‖f.Ω‖ = 1
  vacuum : LinearMap.range (f.J.cut 0).toLinearMap = Submodule.span ℂ ({f.Ω} : Set f.H)
  boost : ∀ p ∈ jointSupport f.J.μ, ∀ u : ℝ, 0 < u → ∃ q ∈ jointSupport f.J.μ,
      q.1 = (u * (p.1 - ‖p.2‖) + (p.1 + ‖p.2‖)/u)/2

theorem OrbitInputs.inputs {f : Fiber ι κ} {e : ℝ} {c : Costs}
    (h : OrbitInputs f e c) : Inputs f e c := by
  refine ⟨?_,h.tests,h.cyclic,h.ward,h.normalized,h.vacuum,h.boost⟩
  obtain ⟨p,K,hk,hc,hs⟩ := h.shells
  intro E he hu m
  refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr ?_
  intro i _
  obtain ⟨w⟩ := hs E he hu i
  have hg := magnitude_nonneg f.G E
  exact (interpolate hk he hg w m).trans (mul_le_mul_of_nonneg_right hc (by positivity))

/-- A single tolerance test at the least admissible integer order, or
any larger order compatible with the common high-band growth exponent. -/
theorem registered_test [SigmaFinite μ] {r : Disintegration J μ F} (full : FullSections r)
    (sub : Subtractive r) (A : ι → H →L[ℂ] H)
    (acts : ∀ i, Acts r (A i) (fun t => (F t).hook i)) (c : Costs)
    {N : ℕ} (hN : 25 ≤ N) (hm : 2*c.m < N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e →
      (∀ᵐ t ∂μ, OrbitInputs (F t) e c) →
      magnitude (block J A) e ≤ δ * e^5 →
      (∀ᵐ t ∂μ, Gap (F t) (e/4)) ∧ J.cut (e/4) = J.cut 0 ∧
      (∀ v, J.cut (e/4) v = v ↔ ∀ᵐ t ∂μ, r.sections v t ∈
        Submodule.span ℂ ({(F t).Ω} : Set (F t).H)) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (e/4)^2 ≤ p.1^2 - ‖p.2‖^2 := by
  obtain ⟨δ,hδ,h⟩ := global_test full A acts c (a := 25) (by norm_num) hN hm
    (by norm_num; omega)
  refine ⟨δ,hδ,?_⟩
  intro e he data
  exact h e he (cut_action sub e) (data.mono fun _ h => h.inputs)

end XuGap.Sprint21

#print axioms XuGap.Sprint21.read_zero
#print axioms XuGap.Sprint21.cut_zero_iff
#print axioms XuGap.Sprint21.cut_fixed_iff
#print axioms XuGap.Sprint21.cut_action
#print axioms XuGap.Sprint21.OrbitInputs.inputs
#print axioms XuGap.Sprint21.registered_test
