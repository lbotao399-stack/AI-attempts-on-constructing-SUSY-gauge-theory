import ChargeLimit.Periodic.Completion

/-! Stability of the full vector operator from the weighted Wilson estimate. Neither completion term is dropped. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FiniteDet (momentum slot)
open Screening (mesh mesh_pos)
open Infrared (z)
variable {N : ℕ+} {h m n K : ℝ} {u v w : Space} {x y : Lattice N}
  {i j a b : Fin 4} {c : Root} {s : Bool} {t : ℂ}
open RealWave (Pair)
open FiniteDet (flat move translate)
open scoped ComplexConjugate
namespace Probe
variable (p : Probe)

def H (h : ℝ) (t : ℂ) := p.Aᵥ h * p.W t * p.Aᵥ h
def V (h : ℝ) (t : ℂ) := p.Aᵥ h * p.Q h t * p.Aᵥ h

lemma V_eq (h : ℝ) (t : ℂ) :
    p.V h t = p.H h t +
      ((p.Aᵥ h * p.R t * p.S h t * p.S h t * (p.L t * p.Aᵥ h)) +
        ((h:ℂ) • p.Aᵥ h) * FiniteDet.copies (p.T h t * p.T h t * p.T h t) *
        ((h:ℂ) • p.Aᵥ h)) := by
  have he : p.Q h t = p.W t + (p.R t * p.S h t * p.S h t * p.L t +
      (h:ℂ)^2 • FiniteDet.copies (p.T h t * p.T h t * p.T h t)) := rfl
  rw [V,he,H]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_smul,
    Matrix.smul_mul,smul_smul,sq]

def completionCap (m : ℝ) :=
  2 * (2 * (2 * gradCap m * sumCap m) * sumCap m) * gradCap m +
  2 * (2 * 1 * (16 * cubeCap m)) * 1

lemma stable_V (hm : 0 < m) (hw : Bound p.length K (p.H (p.mass m))) :
    Bound p.length (K + completionCap m) (p.V (p.mass m)) := by
  have hn := p.pos.le
  obtain ⟨hs,ht⟩ := p.stable_parts hm
  have hv := Bound.const le_rfl hn (scaled p.N Pol (p.mass_pos hm))
  have h₁ := (((p.grad_left hm).mul hs hn).mul hs hn).mul (p.adj_right hm) hn
  have h₂ := (hv.mul ht hn).mul hv hn
  rw [show p.V (p.mass m) = _ from funext (p.V_eq (p.mass m))]
  exact hw.add (h₁.add h₂ hn) hn

end Probe

end ChargeLimit.VectorLoop.WindowBound
