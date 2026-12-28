import XuGap.SpectralCoordinates
import XuGap.ChartTranslation

/-!
# Gluing the vacuum vectors of all bounded energy bands

Use the least integral cutoff above the energy coordinate. All
identifications take place off the countable union of the pertinent
exceptional sets for one field vector at a time.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}

    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {μ : Measure Momentum}

variable (C : MultipletChart Z F)

def MultipletChart.vacuumVector (e : ℝ) : V →ₗ[ℂ] H where
  toFun v := C.full v e Z.fields.vacuum
  map_add' v w := by rw [map_add,Pi.add_apply,ContinuousLinearMap.add_apply]
  map_smul' c v := by rw [map_smul,Pi.smul_apply,ContinuousLinearMap.smul_apply]; rfl

theorem MultipletChart.nested {e r : ℝ} (h : e ≤ r) (v : V) :
    compressed (J.cut e) (C.full v r) = C.full v e := by
  have a (p : Bool) : J.cut e * C.part p r v * J.cut e = C.part p e v :=
    physicalPoint_nested (Z.fields.form (C.label p v)) h 0
  rw [C.split,C.split,compressed,mul_add,add_mul,a,a]

theorem MultipletChart.restrict_vacuum {e r : ℝ} (he : 0 ≤ e) (h : e ≤ r) (v : V) :
    J.cut e (C.vacuumVector r v) = C.vacuumVector e v := by
  change J.cut e (C.full v r Z.fields.vacuum) = C.full v e Z.fields.vacuum
  rw [← C.nested h v,compressed,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,J.cut_ground Z.ground he]

def MultipletChart.vacuumScope : Set H :=
  {x | ∃ e : ℝ, 0 ≤ e ∧ ∃ v, C.vacuumVector e v = x}

theorem MultipletChart.mem_scope {e : ℝ} (he : 0 ≤ e) (v : V) :
    C.vacuumVector e v ∈ C.vacuumScope :=
  ⟨e,he,v,rfl⟩

variable (D : SpectralCoordinates J μ Y C.vacuumScope)

def MultipletChart.amplitude (k : Momentum) : V →ₗ[ℂ] Y :=
  (D.eval k).comp (C.vacuumVector ⌈k 0⌉₊)

theorem MultipletChart.band_agreement {e r : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r) (v : V) :
    ∀ᵐ k ∂μ, k 0 ≤ e → k 0 ≤ r →
      D.eval k (C.vacuumVector e v) = D.eval k (C.vacuumVector r v) := by
  filter_upwards [D.energy e _ (C.mem_scope (he.trans (le_max_left e r)) v),
    D.energy r _ (C.mem_scope (hr.trans (le_max_right e r)) v)] with k h g
  intro hk hl
  rw [C.restrict_vacuum he (le_max_left _ _),if_pos hk] at h
  rw [C.restrict_vacuum hr (le_max_right _ _),if_pos hl] at g
  exact h.trans g.symm

theorem MultipletChart.band_amplitude {e : ℝ} (he : 0 ≤ e) (v : V) :
    ∀ᵐ k ∂μ, k 0 ≤ e → D.eval k (C.vacuumVector e v) = C.amplitude D k v := by
  have h := ae_all_iff.mpr (fun n : ℕ =>
    C.band_agreement D he (Nat.cast_nonneg n) v)
  filter_upwards [h] with k hk
  exact fun a => hk ⌈k 0⌉₊ a (Nat.le_ceil (k 0))

theorem MultipletChart.band_indicator {e : ℝ} (he : 0 ≤ e) (v : V) :
    ∀ᵐ k ∂μ, D.eval k (C.vacuumVector e v) =
      if k ∈ forwardCut e then C.amplitude D k v else 0 := by
  filter_upwards [D.forward e _ (C.mem_scope he v),C.band_amplitude D he v] with k h a
  rw [C.restrict_vacuum he le_rfl] at h
  by_cases hf : k ∈ forwardCut e
  · rw [if_pos hf]
    exact a hf.2.1
  · simpa only [if_neg hf] using h

#print axioms XuGap.MultipletChart.nested
#print axioms XuGap.MultipletChart.restrict_vacuum
#print axioms XuGap.MultipletChart.mem_scope
#print axioms XuGap.MultipletChart.band_agreement
#print axioms XuGap.MultipletChart.band_amplitude
#print axioms XuGap.MultipletChart.band_indicator

end XuGap
