import D4Bridge.OrderedRegulator
import ScatterSelection

/-! Choose the physical prices, the normalized pair law and all countably many cut laws in one compact product. The regulators agree at every index. -/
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

theorem shared_cutoffs (h : Admissible v w d₀ A l) {φ : ℕ → ℕ} (q : StrictMono φ)
    (hz : ∀ i, 0 ≤ z i) :
    ∃ (L : OrderedBoxes v w d₀ A l) (K : CutLimits A l hz) (η : ℕ → ℕ),
      StrictMono η ∧ L.φ = φ ∘ η ∧ K.φ = L.φ ∧ K.ψ = L.ψ ∧ K.readAt = L.stage := by
  letI := pair_compact
  letI := pair_countable
  obtain ⟨N,t⟩ := on_stages A
  let obs (i j : ℕ) :=
    let b := A.fixed (l i) (φ j)
    (readings b (3^p.j),pairStage b,allCuts b hz)
  let T := prices v d₀ ×ˢ (stages ×ˢ (Set.univ : Set (I → ℕ → PairBall)))
  have co : IsCompact T :=
    (prices_closed v d₀).prod (compact_stages.prod isCompact_univ)
  have hi (i : ℕ) : ∀ᶠ j in atTop, obs i j ∈ T := by
    filter_upwards [q.tendsto_atTop.eventually (h.holds i),
      q.tendsto_atTop.eventually (eventually_ge_atTop N)] with j hj hg
    exact ⟨(compensated_margins hj).2.2,(t (l i) _ hg).2.2.2.2,Set.mem_univ _⟩
  obtain ⟨u,y,η,ψ,hη,hψ,inn,mem,out⟩ := ordered_selection obs T co hi
  let L : OrderedBoxes v w d₀ A l :=
    ⟨h,φ ∘ η,ψ,q.comp hη,hψ,fun i => (u i).1,y.1,
      fun i => ⟨(inn i).1.1,(continuous_fst.tendsto _).comp (inn i).2⟩,mem.1,(continuous_fst.tendsto _).comp out⟩
  let K : CutLimits A l hz :=
    ⟨⟨φ ∘ η,ψ,q.comp hη,hψ,fun i => (u i).2.1,y.2.1,
      fun i => ⟨(inn i).1.2.1,((continuous_fst.comp continuous_snd).tendsto _).comp (inn i).2⟩,mem.2.1,((continuous_fst.comp continuous_snd).tendsto _).comp out⟩,
      fun i => (u i).2.2,y.2.2,fun i => ((continuous_snd.comp continuous_snd).tendsto _).comp (inn i).2,((continuous_snd.comp continuous_snd).tendsto _).comp out⟩
  exact ⟨L,K,η,hη,rfl,rfl,rfl,rfl⟩

#print axioms XuGap.NativeSchwartz.shared_cutoffs
end XuGap.NativeSchwartz
