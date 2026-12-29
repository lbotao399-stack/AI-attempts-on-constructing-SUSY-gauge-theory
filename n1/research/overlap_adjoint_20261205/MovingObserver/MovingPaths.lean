import MovingBranch

/-! Measurability in the native path coefficients and wave, with all
endpoint labels and transport matrices present. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000


open XuGap.PositiveHistory
scoped instance fibreMeas : MeasurableSpace Fibre := borel Fibre
scoped instance fibreBorel : BorelSpace Fibre := ⟨rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}

theorem measurable_operator (A : Ω → Fine n →ₗ[ℂ] Fine m)
    (h : ∀ x, Measurable (fun ω => A ω x)) :
    Measurable (fun ω => (A ω).toContinuousLinearMap) := by
  let e := (EuclideanSpace.basisFun (Slot n) ℂ).toBasis
  let L : (Slot n → Fine m) →ₗ[ℂ] (Fine n →L[ℂ] Fine m) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (e.constr ℂ).toLinearMap
  have he (ω) : L (fun j => A ω (e j)) = (A ω).toContinuousLinearMap :=
    congrArg LinearMap.toContinuousLinearMap (e.constr_self ℂ (A ω))
  have hv : Measurable (fun ω j => A ω (e j)) := measurable_pi_iff.mpr (fun j => h (e j))
  simpa only [Function.comp_def,he] using L.continuous_of_finiteDimensional.measurable.comp hv

theorem measurable_reading (F : Ω → Fine n →ₗ[ℂ] Fine n)
    (hf : ∀ f : Ω → Slot n → ℂ, Measurable f →
      Measurable (fun ω => row (F ω (column (f ω))))) :
    Measurable (fun ω => (F ω).toContinuousLinearMap) := by
  apply measurable_operator
  intro x
  have h := column_continuous.measurable.comp (hf (fun _ => row x) measurable_const)
  simpa only [Function.comp_def,column_row] using h

variable {Λ : Type*} [Fintype Λ]
  (p : Ω → Site m → Site n × Λ → ℝ)
  (T : Ω → Site m → Site n × Λ → Fibre →ₗᵢ[ℂ] Fibre) (b : ℝ) (W : Ω → ℝ)

theorem measurable_paths
    (hp : ∀ i a, Measurable fun ω => p ω i a)
    (hT : ∀ i a v, Measurable fun ω => T ω i a v)
    (hW : Measurable W) :
    Measurable fun ω => (measured (p ω) (T ω) b (W ω)).toContinuousLinearMap := by
  apply measurable_operator
  intro x
  have hw : Measurable (fun ω => wave b (W ω)) :=
    (hW.div measurable_const).exp.div measurable_const
  have hs (i) : Measurable fun ω => site i (measured (p ω) (T ω) b (W ω) x) := by
    simp only [measured,retained_site]
    exact (hw.mul measurable_const).complex_ofReal.smul
      (Finset.measurable_sum _ fun a _ =>
        (hp i a).complex_ofReal.smul (hT i a (site a.1 x)))
  have ht : Measurable (fun ω (i : Slot m) => site i.1 (measured (p ω) (T ω) b (W ω) x) i.2) :=
    measurable_pi_iff.mpr fun i =>
      ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 4 × Fin 3 => ℂ) i.2).continuous.measurable.comp (hs i.1))
  exact (PiLp.continuous_equiv_symm 2 (fun _ : Slot m => ℂ)).measurable.comp ht

#print axioms XuGap.MovingObserver.measurable_operator
#print axioms XuGap.MovingObserver.measurable_reading
#print axioms XuGap.MovingObserver.measurable_paths

end XuGap.MovingObserver
