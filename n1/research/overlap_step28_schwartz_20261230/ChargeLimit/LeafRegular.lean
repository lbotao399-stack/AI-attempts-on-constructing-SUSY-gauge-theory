import ChargeLimit.TreeGauge
import ChargeLimit.AdapterEndpoint
import ChargeLimit.CenterSafe

/-! Admitted fields and continuity of the actual overlap along a general differentiable fine path at the identity. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {c : SU2 → ℝ}

theorem Tangent.cont (h : Tangent U A) : ContinuousAt U 0 := by
  apply tendsto_pi_nhds.mpr
  rintro ⟨x,i⟩
  rw [tendsto_subtype_rng]
  exact (h x i).matrix.continuousAt

theorem Tangent.regular (h : Tangent u D) (hc : IsCutoff c) :
    ∀ᶠ t in 𝓝 0, Regular (fermionLinks (u t)) := by
  let w := wilsonFamily N 1 hc
  have hp : 0 < w.density (u 0) := by rw [h.cold]; exact Adapter.cold hc 1 N
  have ht := (w.continuous.tendsto (u 0)).comp h.cont.tendsto
  filter_upwards [ht.eventually (lt_mem_nhds hp)] with t he
  exact w.regular _ (ne_of_gt he)

theorem Tangent.operator (h : Tangent u D) (hc : IsCutoff c) :
    ContinuousAt (fun t => Center.operator (u t)) 0 := by
  have he := h.regular hc
  have ht : Tendsto u (𝓝 0) (𝓝[{V | Regular (fermionLinks V)}] (u 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.cont,he⟩
  exact (Center.continuous_operator N (u 0) he.self_of_nhds).tendsto.comp ht

theorem Tangent.entry (h : Tangent u D) (hc : IsCutoff c) (p q : Component N) :
    ContinuousAt (fun t => Center.operator (u t) p q) 0 :=
  ((continuous_id (X:=FieldOp N)).matrix_elem p q).continuousAt.comp (h.operator hc)

end ChargeLimit.Tree
