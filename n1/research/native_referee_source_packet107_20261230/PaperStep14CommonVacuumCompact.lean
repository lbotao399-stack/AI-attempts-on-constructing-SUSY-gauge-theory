import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Step14 common cutoff subsequence: for every fixed physical period,
the normalized UNDIVIDED vacuum family on one fixed compact complex
coupling disk has its own finite bound and common modulus. No uniform
constant across periods and no division by a potentially zero vacuum. -/
noncomputable section
open Set Filter Topology Metric
open scoped BoundedContinuousFunction
namespace Paper.Step14CommonVacuumCompact

theorem row_compact {K:Type*} [MetricSpace K] [CompactSpace K]
    (F:ℕ→K →ᵇ ℂ) (M L:ℝ) (hL:0≤L)
    (hbound:∀ n x,‖F n x‖≤M)
    (hlip:∀ n x y,dist (F n x) (F n y)≤L*dist x y) :
    IsCompact (closure (Set.range F)) := by
  apply BoundedContinuousFunction.arzela_ascoli (closedBall (0:ℂ) M) (isCompact_closedBall _ _)
  · intro f x hf
    obtain ⟨n,rfl⟩:=hf
    simpa [mem_closedBall,dist_zero_right] using hbound n x
  · intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hLp:0<L+1:=by linarith
    refine ⟨ε/(L+1),div_pos hε hLp,?_⟩
    intro y hy i
    obtain ⟨n,hn⟩:=i.property
    rw [←hn]
    calc
      _≤L*dist x y:=hlip n x y
      _≤(L+1)*dist x y:=mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _<(L+1)*(ε/(L+1)):=mul_lt_mul_of_pos_left (by simpa [dist_comm] using hy) hLp
      _=ε:=by field_simp

/-- A single common cutoff subsequence for EVERY row of the countable
family of periods, levels, and any other prescribed countable compact
readout classes. Each row converges uniformly on its own compact domain.
The proof does not choose a new bare coupling for the second row. -/
theorem common_cutoff_subseq {K:ℕ→Type*}
    [∀ i,MetricSpace (K i)] [∀ i,CompactSpace (K i)]
    (F:(i:ℕ)→ℕ→K i →ᵇ ℂ) (M L:ℕ→ℝ)
    (hL:∀ i,0≤L i)
    (hbound:∀ i n x,‖F i n x‖≤M i)
    (hlip:∀ i n x y,dist (F i n x) (F i n y)≤L i*dist x y) :
    ∃ φ:ℕ→ℕ, StrictMono φ ∧
      ∃ Δ:(i:ℕ)→K i →ᵇ ℂ, ∀ i,
        Tendsto (fun n=>F i (φ n)) atTop (𝓝 (Δ i)) := by
  letI : MetricSpace ((i:ℕ)→K i →ᵇ ℂ):=PiCountable.metricSpace
  let S : Set ((i:ℕ)→K i →ᵇ ℂ):={g|∀ i,g i∈closure (Set.range (F i))}
  have hS:IsCompact S:=isCompact_pi_infinite (fun i=>
    row_compact (F i) (M i) (L i) (hL i) (hbound i) (hlip i))
  have hmem:∀ n:ℕ,(fun i=>F i n)∈S:=fun n i=>subset_closure ⟨n,rfl⟩
  obtain ⟨g,_,φ,hφ,ht⟩:=hS.tendsto_subseq hmem
  exact ⟨φ,hφ,g,fun i=>tendsto_pi_nhds.1 ht i⟩

/-- The conclusion above is genuine uniform convergence on each
compact coupling disk, not merely convergence on dense rational β. -/
theorem common_cutoff_uniform {K:ℕ→Type*}
    [∀ i,MetricSpace (K i)] [∀ i,CompactSpace (K i)]
    (F:(i:ℕ)→ℕ→K i →ᵇ ℂ) (M L:ℕ→ℝ)
    (hL:∀ i,0≤L i)
    (hbound:∀ i n x,‖F i n x‖≤M i)
    (hlip:∀ i n x y,dist (F i n x) (F i n y)≤L i*dist x y) :
    ∃ φ:ℕ→ℕ, StrictMono φ ∧
      ∃ Δ:(i:ℕ)→K i →ᵇ ℂ, ∀ i,
        TendstoUniformly (fun n x=>F i (φ n) x) (Δ i) atTop := by
  obtain ⟨φ,hφ,Δ,hΔ⟩:=common_cutoff_subseq F M L hL hbound hlip
  exact ⟨φ,hφ,Δ,fun i=>BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hΔ i)⟩

end Paper.Step14CommonVacuumCompact
#print axioms Paper.Step14CommonVacuumCompact.row_compact
#print axioms Paper.Step14CommonVacuumCompact.common_cutoff_subseq
#print axioms Paper.Step14CommonVacuumCompact.common_cutoff_uniform
