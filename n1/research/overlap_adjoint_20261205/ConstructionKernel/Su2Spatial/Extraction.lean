import Su2Spatial.ThermalRows

/-! One subsequence of thermal periods works for all spatial limits, across all degrees, all ordered lists of lattice slots and all bounded Borel coefficients. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

def commonThermal (R : ℕ → ℕ → FixedRegulator) (m : ℝ) : Prop :=
  ∀ b k : ℕ, ∀ v : Fin k → CoverSlot, ∀ c : (CellLink b → SU2) → ℂ,
    Measurable c → (∃ M : ℝ, ∀ W, ‖c W‖ ≤ M) →
      CauchySeq (fun t => spatialRead (R t) m (localWord (cellScalar c) v))

variable {R : ℕ → ℕ → FixedRegulator} {β : ℝ}

theorem thermal_subsequence (h : spatialFamily R β m) (hm : 0 < m) (hu : m ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ commonThermal (R ∘ φ) m := by
  classical
  choose D hD hb ha using h.dense hm hu
  letI : ∀ b N, Countable (D b N) := fun b N => (hD b N).to_subtype
  let J := Σ b : ℕ, Σ N : ℕ, Σ k : ℕ, (Fin k → CoverSlot) × (D b N)
  let z := fun (t : ℕ) (j : J) => spatialRead (R t) m (localWord (cellScalar j.2.2.2.2.val) j.2.2.2.1)
  let M := fun j : J => (j.2.1:ℝ) * (Real.sqrt m⁻¹)^j.2.2.1
  have hx : ∀ t j, ‖z t j‖ ≤ M j := by
    rintro t ⟨b,N,k,v,c⟩
    obtain ⟨hc,bc⟩ := hb b N c.val c.property
    exact h.cost hm hu v hc (Nat.cast_nonneg N) bc t
  obtain ⟨φ,hφ,hz⟩ := disk_subsequence z M hx
  refine ⟨φ,hφ,?_⟩
  rintro b k v c hc ⟨M,hM⟩
  obtain ⟨N,hN⟩ := exists_nat_gt M
  apply uniform_cauchy
  intro ε hε
  obtain ⟨a,had,he⟩ := ha b N c hc (fun W => (hM W).trans hN.le) k ε hε
  let j : J := ⟨b,N,k,v,a,had⟩
  exact ⟨fun n => z (φ n) j,hz j,hφ.tendsto_atTop.eventually (he v)⟩

theorem two_extractions (s : FixedRegulator) (hm : 0 < m) (hu : m ≤ 1) :
    ∃ (u : ℕ → ℕ) (v : ℕ → ℕ → ℕ), StrictMono u ∧ (∀ t, StrictMono (v t)) ∧
      let R := fun t j => enlarge s (u t) (v t j)
      spatialFamily R s.beta m ∧ commonThermal R m := by
  have h : Tendsto (fun j : ℕ => 2*(j+1)) atTop atTop :=
    tendsto_atTop_mono (fun j => show j ≤ 2*(j+1) by omega) tendsto_id
  choose v hv hw using fun t => common_subsequence (enlarge s t) (fun _ _ => rfl) h
    s.beta m (fun _ => rfl) hm hu
  let R := fun t j => enlarge s t (v t j)
  have hf : spatialFamily R s.beta m :=
    ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun t => h.comp (hv t).tendsto_atTop,h,hw⟩
  obtain ⟨u,hu,hc⟩ := thermal_subsequence hf hm hu
  exact ⟨u,v ∘ u,hu,fun t => hv (u t),hf.extract hu,hc⟩

end Thermal.Su2Construction
end
