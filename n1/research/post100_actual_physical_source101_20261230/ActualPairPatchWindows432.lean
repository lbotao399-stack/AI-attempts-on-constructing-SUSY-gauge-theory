import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ActualPairPatchRN432

/-- One actual undivided positive raw read and its held-terminal
RN coefficient.  This is the original 947 raw history structure
without a finite roster. -/
structure RawRead {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure X) (base : Measure Ω) (terminal : Ω→X) (Z : ℝ) where
  w : Ω→ℝ≥0∞
  hw : Measurable w
  raw : Measure Ω
  hRaw : raw=base.withDensity w
  hFinite : IsFiniteMeasure raw
  K : X→ℝ
  hAC : raw.map terminal ≪ μ
  hDensity : K =ᵐ[μ] fun U => ((raw.map terminal).rnDeriv μ U).toReal
  hMass : Z = raw.real univ

/-- Exactly one actual terminal patch, positive on complement because
the underlying history coefficient is nonnegative. -/
theorem raw_patch_lower {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure X) [IsFiniteMeasure μ] (base : Measure Ω)
    (terminal : Ω→X) (ht : Measurable terminal)
    (Z L : ℝ) (A : Set X) (hA : MeasurableSet A)
    (T : RawRead μ base terminal Z)
    (hFloor : ∀ U∈A, L≤T.K U) :
    μ.real A * L ≤ Z := by
  letI : IsFiniteMeasure T.raw := T.hFinite
  have hi : Integrable T.K μ := Measure.integrable_toReal_rnDeriv.congr T.hDensity.symm
  have hNon : ∀ᵐ U ∂μ, 0≤T.K U := by
    filter_upwards [T.hDensity] with U hU
    rw [hU]
    exact ENNReal.toReal_nonneg
  have hLE : (A.indicator (fun _ : X => L)) ≤ᵐ[μ] T.K := by
    filter_upwards [hNon] with U hU
    by_cases he : U∈A
    · rw [Set.indicator_of_mem he]
      exact hFloor U he
    · rw [Set.indicator_of_notMem he]
      exact hU
  have hZ : (∫ U, T.K U ∂μ)=Z := by
    calc
      _=∫ U, ((T.raw.map terminal).rnDeriv μ U).toReal ∂μ := integral_congr_ae T.hDensity
      _=(T.raw.map terminal).real univ := Measure.integral_toReal_rnDeriv T.hAC
      _=T.raw.real univ := by
        rw [measureReal_def,measureReal_def,Measure.map_apply ht MeasurableSet.univ,preimage_univ]
      _=Z := T.hMass.symm
  have hm := integral_mono_ae ((integrable_const L).indicator hA) hi hLE
  rw [integral_indicator_const L hA, smul_eq_mul, hZ] at hm
  exact hm

theorem raw_upper {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure X) [IsProbabilityMeasure μ] (base : Measure Ω)
    (terminal : Ω→X) (ht : Measurable terminal)
    (Z C : ℝ) (T : RawRead μ base terminal Z)
    (hCeil : ∀ᵐ U ∂μ, T.K U≤C) :
    Z≤C := by
  letI : IsFiniteMeasure T.raw := T.hFinite
  have hi : Integrable T.K μ := Measure.integrable_toReal_rnDeriv.congr T.hDensity.symm
  have hZ : (∫ U, T.K U ∂μ)=Z := by
    calc
      _=∫ U, ((T.raw.map terminal).rnDeriv μ U).toReal ∂μ := integral_congr_ae T.hDensity
      _=(T.raw.map terminal).real univ := Measure.integral_toReal_rnDeriv T.hAC
      _=T.raw.real univ := by
        rw [measureReal_def,measureReal_def,Measure.map_apply ht MeasurableSet.univ,preimage_univ]
      _=Z := T.hMass.symm
  have q := integral_mono_ae hi (integrable_const C) hCeil
  rw [hZ, integral_const, measureReal_def, measure_univ] at q
  simpa using q

/-- Distinct terminal patches for vacuum and marked polynomial,
with the SAME original base law and terminal map. No assumption of
a separately normalized pair law. -/
theorem actual_single_pair_two_patch_ratio {X Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure X) [IsProbabilityMeasure μ] (base : Measure Ω)
    (terminal : Ω→X) (ht : Measurable terminal)
    (Z P C Lvac Lpair : ℝ)
    (Av Ap : Set X) (hv : MeasurableSet Av) (hp : MeasurableSet Ap)
    (hAv : 0<μ.real Av) (hAp : 0<μ.real Ap)
    (hLv : 0<Lvac) (hLp : 0<Lpair) (hC : 0<C)
    (V : RawRead μ base terminal Z) (M : RawRead μ base terminal P)
    (hV : ∀ U∈Av, Lvac≤V.K U) (hM : ∀ U∈Ap, Lpair≤M.K U)
    (hCeil : ∀ᵐ U ∂μ, V.K U≤C) :
    0<Z ∧ Z≤C ∧ μ.real Ap*Lpair/C≤P/Z := by
  have hZ : 0<Z := (mul_pos hAv hLv).trans_le
    (raw_patch_lower μ base terminal ht Z Lvac Av hv V hV)
  have hP := raw_patch_lower μ base terminal ht P Lpair Ap hp M hM
  have hZ' := raw_upper μ base terminal ht Z C V hCeil
  refine ⟨hZ,hZ',?_⟩
  apply (le_div_iff₀ hZ).2
  have h0 : 0≤μ.real Ap*Lpair/C := (div_pos (mul_pos hAp hLp) hC).le
  calc
    _ ≤ (μ.real Ap*Lpair/C)*C := mul_le_mul_of_nonneg_left hZ' h0
    _ = μ.real Ap*Lpair := div_mul_cancel₀ _ hC.ne'
    _ ≤ P := hP

/-- Verbatim quantifier and inequality shape of #2057 PairWindows,
with its literal physical vacuum and pairInt real scalar functions
supplied at the adapter. -/
def LiteralWindows (vac pair : ℕ→ℕ→ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ m : ℕ, ∃ I : Finset ℕ, I.Nonempty ∧ (∀ i ∈ I, m ≤ i) ∧
    ∀ᶠ N in atTop, b*(∑ i∈I,vac i N) ≤ ∑ i∈I,pair i N

/-- One fixed physical smooth pair, with compensation exactly common
to numerator and denominator and the cutoff-first nested eventually.
No profile may be selected after the cutoff. -/
theorem literal_windows_of_compensated_floor
    (vac pair w : ℕ→ℕ→ℝ) (b C : ℝ) (hb : 0<b) (hC : 0<C)
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      Real.exp (-w i N)*vac i N≤C ∧ b≤Real.exp (-w i N)*pair i N) :
    LiteralWindows vac pair := by
  refine ⟨b/C,div_pos hb hC,fun m=>?_⟩
  obtain ⟨i,hi,good⟩ := ((eventually_ge_atTop m).and h).exists
  refine ⟨{i},Finset.singleton_nonempty _,by simpa using hi,?_⟩
  filter_upwards [good] with N hN
  simp only [Finset.sum_singleton]
  have h1 : (b/C)*(Real.exp (-w i N)*vac i N) ≤ b := by
    calc
      _≤(b/C)*C:=mul_le_mul_of_nonneg_left hN.1 (div_pos hb hC).le
      _=b:=div_mul_cancel₀ _ hC.ne'
  have h2 : Real.exp (-w i N)*((b/C)*vac i N) ≤ Real.exp (-w i N)*pair i N := by
    calc
      _=(b/C)*(Real.exp (-w i N)*vac i N):=by ring
      _≤b:=h1
      _≤_:=hN.2
  by_contra! hlt
  exact (not_lt_of_ge h2) (mul_lt_mul_of_pos_left hlt (Real.exp_pos _))

end ActualPairPatchRN432
#print axioms ActualPairPatchRN432.raw_patch_lower
#print axioms ActualPairPatchRN432.raw_upper
#print axioms ActualPairPatchRN432.actual_single_pair_two_patch_ratio

#print axioms ActualPairPatchRN432.literal_windows_of_compensated_floor

