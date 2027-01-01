import ChargeLimit.ModePlane
import ChargeLimit.ScoreRow

/-! An ordered one-letter Grassmann measurement of a spin and color test vector. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Dispersion

variable {N : ℕ+} {cut : Lattice N} {z : Phase} {u : Component N → ℂ} {i : Fin 4}

def probe (u : Component N → ℂ) : Grassmann N →ₗ[ℂ] ℂ :=
  ∑ p, u p • (Paper.body.toLinearMap.comp (Paper.deriv p))

lemma probe_letter (u : Component N → ℂ) (p : Component N) :
    probe u (gluino p) = u p := by
  simp [probe,LinearMap.sum_apply,Adapter.entry,apply_ite]

theorem probe_row (u : Component N → ℂ) (D : FieldOp N) (p : Component N) :
    probe u (Center.row D p) = (D *ᵥ u) p := by
  simp only [Center.row,map_sum,map_smul,probe_letter,smul_eq_mul,Matrix.mulVec,dotProduct]

def spinRead (u : Component N → ℂ) (F : Adapter.Colors) (D : FieldOp N)
    (x : Lattice N) (α : Fin 4) := ∑ a, ∑ t, Adapter.contracted F α t a * (D *ᵥ u) (x,t,a)

theorem probe_spin (u : Component N → ℂ) (F : Adapter.Colors) (D : FieldOp N)
    (x : Lattice N) (α : Fin 4) :
    probe u (Adapter.spin F D x α) = spinRead u F D x α := by
  simp only [Adapter.spin,map_sum,map_smul,probe_row,smul_eq_mul,spinRead]

theorem probe_gauge (u : Component N → ℂ) (x : Lattice N) (α : Fin 4)
    (g : Fin 4 → Fin 3 → ℝ) :
    probe u (Adapter.row x α g) = ∑ i, ∑ a, (g i a : ℂ) *
      ∑ s, gamma i α s * u (x,s,a) := by
  simp only [Adapter.row,turnField,map_sum,map_smul,probe_letter,smul_eq_mul]

lemma operator_flat (N : ℕ+) :
    Center.operator (N:=N) 1 = overlap (opposite N) (trivialField N) := by
  have he : fermionLinks (N:=N) 1 = trivialField N := by
    funext e
    simp [fermionLinks,trivialField]
  exact congrArg (overlap (opposite N)) he

end ChargeLimit.Dispersion
