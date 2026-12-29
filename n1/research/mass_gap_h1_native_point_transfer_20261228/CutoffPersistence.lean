import D4Bridge.OrderedPersistence
import D4Bridge.RegulatorTails

/-! The normalized pair law and all cuts can also be selected without compensated price hypotheses. This version keeps an arbitrary preceding fine sequence. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open XuGap.MagneticGrid XuGap.MagneticFock947
open XuGap.MagneticMixedDerivatives947 (MagCoord)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {S : MagneticScales} {p : PatchChoice} {W₀ R₀ J₀ r₀ C₀ a₀ e₀ d₀ : ℝ}
    {A : Boxes S} {l : ℕ → ℕ}
    {v : Chosen p S C₀ a₀ r₀ J₀ R₀ e₀} {w : VacuumTime S C₀ a₀ r₀ W₀}
    {f g : MagCoord → ℝ}
variable {I : Type*} [Countable I] {z : I → ContinuousMap UnitBox ℝ}

theorem measured_cutoffs (A : Boxes S) (l : ℕ → ℕ) {φ : ℕ → ℕ}
    (q : StrictMono φ) (hz : ∀ i, 0 ≤ z i) :
    ∃ (K : CutLimits A l hz) (η : ℕ → ℕ), StrictMono η ∧ K.φ = φ ∘ η := by
  letI := pair_compact
  letI := pair_countable
  obtain ⟨N,t⟩ := on_stages A
  let obs (i j : ℕ) :=
    let b := A.fixed (l i) (φ j)
    (pairStage b,allCuts b hz)
  let T := stages ×ˢ (Set.univ : Set (I → ℕ → PairBall))
  have co : IsCompact T := compact_stages.prod isCompact_univ
  have hi (i : ℕ) : ∀ᶠ j in atTop, obs i j ∈ T := by
    filter_upwards [q.tendsto_atTop.eventually (eventually_ge_atTop N)] with j hg
    exact ⟨(t (l i) _ hg).2.2.2.2,Set.mem_univ _⟩
  obtain ⟨u,y,η,ψ,hη,hψ,inn,mem,out⟩ := ordered_selection obs T co hi
  let K : CutLimits A l hz :=
    ⟨⟨φ ∘ η,ψ,q.comp hη,hψ,fun i => (u i).1,y.1,
       fun i => ⟨(inn i).1.1,(continuous_fst.tendsto _).comp (inn i).2⟩,
       mem.1,(continuous_fst.tendsto _).comp out⟩,
     fun i => (u i).2,y.2,fun i => (continuous_snd.tendsto _).comp (inn i).2,
     (continuous_snd.tendsto _).comp out⟩
  exact ⟨K,η,hη,rfl⟩

theorem cutoff_floor (A : Boxes S) (l : ℕ → ℕ) {φ : ℕ → ℕ}
    (q : StrictMono φ) (hz : ∀ i, 0 ≤ z i) {r : ℝ}
    (floor : ∀ᶠ i in atTop, ∀ᶠ k in atTop, r ≤ commonWeight (A.fixed (l i) (φ k)) f g) :
    ∃ K : CutLimits A l hz, (∃ η : ℕ → ℕ, StrictMono η ∧ K.φ = φ ∘ η) ∧
      (∀ t, Even (K.readAt t).side) ∧
      ∀ᶠ t in inOrder, r ≤ commonWeight (K.readAt t) f g := by
  obtain ⟨K,η,hη,eq⟩ := measured_cutoffs A l q hz
  refine ⟨K,⟨η,hη,eq⟩,fun _ => fixed_even A _ _,Filter.eventually_curry_iff.mpr ?_⟩
  filter_upwards [K.large.tendsto_atTop.eventually floor] with i hi
  simp only [CutLimits.readAt,SectorLimits.stage,eq,Function.comp_apply]
  exact hη.tendsto_atTop.eventually hi

#print axioms XuGap.NativeSchwartz.measured_cutoffs
#print axioms XuGap.NativeSchwartz.cutoff_floor
end XuGap.NativeSchwartz
