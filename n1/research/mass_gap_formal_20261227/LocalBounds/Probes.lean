import LocalBounds.Pair
import LocalBounds.Canonical

/-!
# A common finite test request for both C.3 estimates

Both finite sets are fixed before the nonzero condensate, primitive and
shared second orbit. The second representation is the image of the
same two operator orbits under the linear two-column map. No additional
timelike asymptotic or reverse null-block data are requested.
-/
noncomputable section
open Filter Topology MeasureTheory Asymptotics
open scoped InnerProductSpace
namespace XuGap
open UniformGradient Compose

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)
variable {H V W τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {U : Submodule ℂ H} {A : Superalgebra U} {P : ℝ → Op H}

/-- A finite conditional statement. No field, estimate or proof is a
field of a structure. In particular the common scalar cannot vary with
the chart, energy, column, spin direction or shell. -/
def Compose.from_tests (W : Type*) [AddCommGroup W] [Module ℂ W]
    (M : PointMultiplet A V τ) (tr : ℝ → Translations H)
    (read : ℝ → V →ₗ[ℂ] Op H) (T : Op H) (Ω : H) (result : Prop) : Prop :=
  ∃ L : Finset Chart, Covered L ∧ ∃ tests : Finset (Probe L),
    ∃ K : Finset Chart, Covered K ∧ ∃ strict : Finset (Probe K),
      ∀ (Z₀ : Orbit W (Op H)) (v : ℂ) (Y : Momentum → ℝ → ℝ → Z →ₗ[ℂ] W),
      v ≠ 0 →
      (∀ p ∈ tests, Displacement M (blocks tr (positive read)) Z₀ v Y p) →
      (∀ p ∈ strict, StrictDisplacement M
        (post (pair T Ω) (blocks tr (positive read))) (post (pair T Ω) Z₀) v Y p) →
      result

omit [CompleteSpace H] in
theorem Compose.zero_test (M : PointMultiplet A V τ) (f : τ) :
    CoreAdjoint (D1.tested M f 0) (D1.tested M f 0) := by
  simp [CoreAdjoint, D1.tested]

variable (M : PointMultiplet A V τ) (r : EnergyCut (A.P 0) P)
  (tr : ℝ → Translations H) (read : ℝ → V →ₗ[ℂ] Op H)
  (F : ∀ t, ∀ ht : 0 < t, D1.RealSmears M r ht.le)
  (same : ∀ t, ∀ ht : 0 < t, (F t ht).trans = tr t ∧ (F t ht).read = read t)

include same in
theorem Compose.block_laws (κ : ℝ) :
    ∀ᶠ t in lo, ∀ ht : 0 < t,
      D12.Laws (D1.from_smears (D1.generated (F t ht) 0 κ
        (fun n => zero_test M ((F t ht).test n)))) (D12.Canonical.family M r read tr) :=
  Eventually.of_forall fun t ht =>
    D12.Canonical.laws _ read tr (same t ht).2 (same t ht).1

include same in
theorem Compose.all_blocks {Q : ℝ → D2.Block H → Prop}
    (h : ∀ᶠ t in lo, ∀ n, Q t (D12.Canonical.family M r read tr true n t)) :
    ∀ᶠ t in lo, ∀ j n, Q t (D12.blocks (D12.Canonical.family M r read tr) j n t) := by
  filter_upwards [self_mem_nhdsWithin,h] with t (ht : 0 < t) htQ
  intro j n
  let real := D1.generated (F t ht) 0 1 (fun i => zero_test M ((F t ht).test i))
  rw [D12.Canonical.common_block real read tr (same t ht).2 (same t ht).1]
  exact htQ n

include same in
/-- Choose the tests before the microscopic data. The strict estimate
is independent of the orbit that supplies it once its conclusion has
been established. The empty antecedent case is discharged explicitly. -/
theorem Compose.combine_tests (κ : ℝ) (T : Op H) (Ω : H) {result : Prop}
    (finish : (∀ j n, (fun t => T ((D12.channel j).odd A r t
      (D12.blocks (D12.Canonical.family M r read tr) j n t) Ω))
        =o[lo] (fun t => t^4 * Real.sqrt t)) →
      ∃ L : Finset Chart, Covered L ∧ ∃ tests : Finset (Probe L),
        ∀ (Z₀ : Orbit W (Op H)) (v : ℂ) (Y : Momentum → ℝ → ℝ → Z →ₗ[ℂ] W),
          v ≠ 0 → (∀ p ∈ tests, Displacement M (blocks tr (positive read)) Z₀ v Y p) →
          result) :
    from_tests W M tr read T Ω result := by
  obtain ⟨K,hK,strict,run⟩ := timelike (W := W) M r tr read 0 κ
    (D12.Canonical.family M r read tr) T Ω F same
    (fun t ht n => zero_test M ((F t ht).test n)) (block_laws M r tr read F same κ)
  by_cases h : ∀ j n, (fun t => T ((D12.channel j).odd A r t
      (D12.blocks (D12.Canonical.family M r read tr) j n t) Ω))
        =o[lo] (fun t => t^4 * Real.sqrt t)
  · obtain ⟨L,hL,tests,ok⟩ := finish h
    exact ⟨L,hL,tests,K,hK,strict,fun Z₀ v Y hv hm _ => ok Z₀ v Y hv hm⟩
  · exact ⟨K,hK,∅,K,hK,strict,fun Z₀ v Y hv _ ht =>
      (h (run (post (pair T Ω) Z₀) v Y hv ht)).elim⟩

#print axioms XuGap.Compose.zero_test
#print axioms XuGap.Compose.block_laws
#print axioms XuGap.Compose.all_blocks
#print axioms XuGap.Compose.combine_tests
end XuGap
