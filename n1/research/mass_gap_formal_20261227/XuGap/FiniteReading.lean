import XuGap.CyclicFrame
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Algebraic extension of the finite-coordinate readout

Only finite coordinate sequences occur on the vectors to be tested.
An algebraic retraction gives a pointwise linear map on all vectors.
No bounds are used for this extension outside the tested submodule.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {J : JointSpectrum H} {u : ℕ → H}
    {μ : Measure Momentum}

abbrev SpectralFiber := lp (fun _ : ℕ => ℂ) 2

def fiberEntries : SpectralFiber →ₗ[ℂ] ℕ → ℂ where
  toFun a := a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fiber_retraction :
    ∃ L : (ℕ → ℂ) →ₗ[ℂ] SpectralFiber, L.comp fiberEntries = LinearMap.id := by
  apply LinearMap.exists_leftInverse_of_injective
  rw [LinearMap.ker_eq_bot]
  exact fun _ _ h => Subtype.ext h

def fiberUnit (n : ℕ) : ℂ →L[ℂ] SpectralFiber :=
  lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 n

theorem fiberUnit_apply (n i : ℕ) (c : ℂ) :
    fiberUnit n c i = if i = n then c else 0 := by
  simp only [fiberUnit,lp.singleContinuousLinearMap_apply,lp.coeFn_single]
  by_cases h : i = n
  · subst i
    simp
  · simp [h]

variable (D : CyclicFrame J u μ)

def CyclicFrame.readout (k : Momentum) : H →ₗ[ℂ] SpectralFiber :=
  fiber_retraction.choose.comp (LinearMap.pi fun n =>
    (LinearMap.proj k).comp (D.value n))

def CyclicFrame.window (n : ℕ) (x : H) (k : Momentum) : SpectralFiber :=
  ∑ i ∈ Finset.range n, fiberUnit i (D.value i x k)

theorem CyclicFrame.window_entry (n : ℕ) (x : H) (k : Momentum) (i : ℕ) :
    D.window n x k i = if i < n then D.value i x k else 0 := by
  change fiberEntries (D.window n x k) i = _
  rw [window,map_sum,Finset.sum_apply]
  simp only [fiberEntries,LinearMap.coe_mk,AddHom.coe_mk,fiberUnit_apply,
    Finset.sum_ite_eq,Finset.mem_range]

theorem CyclicFrame.readout_eq {n : ℕ} {x : H} (hx : J.remainder u n x = 0)
    (k : Momentum) : D.readout k x = D.window n x k := by
  have e : (fun i => D.value i x k) = fiberEntries (D.window n x k) := by
    funext i
    change D.value i x k = D.window n x k i
    rw [D.window_entry]
    split
    · rfl
    next hi => rw [D.vanish (J.remainder_zero u hx (le_of_not_gt hi))]; rfl
  change fiber_retraction.choose (fun i => D.value i x k) = _
  rw [e,← LinearMap.comp_apply,fiber_retraction.choose_spec,LinearMap.id_apply]

theorem CyclicFrame.readout_meas {x : H} (hx : x ∈ J.finitePart u) :
    StronglyMeasurable fun k => D.readout k x := by
  obtain ⟨n,hn⟩ := hx
  simp_rw [D.readout_eq hn,window]
  exact (Finset.range n).stronglyMeasurable_sum (fun i _ =>
    (fiberUnit i).continuous.comp_stronglyMeasurable (D.meas i x).stronglyMeasurable)

theorem CyclicFrame.readout_multiply [IsFiniteMeasure μ] (x : H) {f}
    (hf : BoundedSymbol f) :
    ∀ᵐ k ∂μ, D.readout k (J.read f x) = f (splitPosition k) • D.readout k x := by
  filter_upwards [ae_all_iff.mpr fun n => D.intertwine n x hf] with k hk
  change fiber_retraction.choose (fun i => D.value i (J.read f x) k) =
    f (splitPosition k) • fiber_retraction.choose (fun i => D.value i x k)
  rw [← map_smul]
  exact congrArg fiber_retraction.choose (funext hk)

#print axioms XuGap.fiber_retraction
#print axioms XuGap.fiberUnit_apply
#print axioms XuGap.CyclicFrame.window_entry
#print axioms XuGap.CyclicFrame.readout_eq
#print axioms XuGap.CyclicFrame.readout_meas
#print axioms XuGap.CyclicFrame.readout_multiply

end XuGap
