import ChargeLimit.LeafReadout
import ChargeLimit.LeafSpin
import ChargeLimit.LeafCurrent

/-! Every lift attaining the least quadratic coefficient has the same linearized clover in every color. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {c : SU2 → ℝ} (K : Force.Collar c) {β : ℝ}

lemma Tangent.optimal (h : Tangent u D) (k : Tangent U A)
    (hp : ∀ t, fermionLinks (u t) = U t) :
    HasCost u (effective A / 4) ↔ Aligned D A := by
  rw [aligned_iff ((fiber k D).mpr ⟨u,h,hp⟩)]
  constructor
  · intro hc
    linarith only [cost_unique hc h.cost]
  intro he
  rw [← he]
  exact h.cost

lemma Tangent.weighted_optimal (h : Tangent u D) (k : Tangent U A)
    (hp : ∀ t, fermionLinks (u t) = U t) (hb : β ≠ 0) (hz : 0 < factor K β) :
    HasRate β c u (factor K β * (effective A / 4)) ↔ Aligned D A := by
  rw [aligned_iff ((fiber k D).mpr ⟨u,h,hp⟩)]
  constructor
  · intro hc
    have he := tendsto_nhds_unique (h.weight K hb).2 hc.2
    linarith only [mul_left_cancel₀ hz.ne' he]
  intro he
  rw [← he]
  exact h.weight K hb

def field (A : Links N) (x : Sites N) : Adapter.Colors :=
  fun i j a => (sample (Whitney.minimizing N (A a)) i j x : ℂ)

theorem measured_eq (hd : Aligned D A) (x : Sites N) : measured D x = field A x := by
  funext i j a
  simp only [measured,field,hd a]

theorem spin_minimum (k : Tangent U A) (hf : Feasible U u)
    (hm : HasCost u (effective A / 4)) (hc : IsCutoff c) (hb : β ≠ 0)
    (φ : Grassmann N →ₗ[ℂ] ℂ) (x : Sites N) (α : Fin 4) :
    HasDerivAt (fun t => φ ((4/(β:ℂ)) • Equation.spinRow β x α (u t)))
      (φ (-Adapter.spin (field A x) (Center.operator 1) x α)) 0 := by
  obtain ⟨D,h,_⟩ := smooth_iff.mp hf.1
  rw [← measured_eq ((h.optimal k hf.2).mp hm)]
  exact h.spin_row hc hb φ x α

end ChargeLimit.Tree
