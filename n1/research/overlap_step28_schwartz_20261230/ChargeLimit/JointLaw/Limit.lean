import ChargeLimit.JointLaw.Family

/-! With scalar critical normalization the entire upper and lower pair tables converge in the strong dual along a common subsequence. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Haar (Face)
open Matrix
open Plaquette (Mode chiralize canonical)
open Plaquettes (Path critical)
open scoped SchwartzMap
variable {R : ℝ} {N : ℕ+} {c : SU2 → ℝ} {L : Ordered.Regulators}
  {A B : Matrix Face Face ℝ} {p q : Face}
variable {n : ℕ → ℕ+} {a β : ℕ → ℝ}

def distribution (s : Bool) (A : Matrix Face Face ℝ) : Matrix Mode Mode Contact.Dual :=
  Matrix.of fun i j => chiralize s A i j • Contact.delta

theorem strong (h : Path atTop n a β c R) (ht : Tendsto (blocks n β c) atTop (𝓝 A)) (s : Bool) :
    Tendsto (signal n a β c s) atTop (𝓝 (distribution s A)) := by
  apply Plaquette.entries.mpr
  intro i j
  have he : Tendsto (fun r => chiralize s (blocks n β c r) i j)
      atTop (𝓝 (chiralize s A i j)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Plaquette.entries.mp ht i.1 j.1)).mul_const _
  exact (JointLaw.exact h s i j).limit h.toScaling he

theorem simultaneous (h : Path atTop n a β c R) :
    ∃ (φ : ℕ → ℕ) (A : Matrix Face Face ℝ), StrictMono φ ∧ A.PosDef ∧
      Tendsto (blocks n β c ∘ φ) atTop (𝓝 A) ∧
      ∀ s, IsUnit (chiralize s A) ∧ (chiralize s A).det = (A.det : ℂ)^2 ∧
        Tendsto (signal n a β c s ∘ φ) atTop (𝓝 (distribution s A)) := by
  obtain ⟨φ,A,hφ,he⟩ := compact h
  have hp := h.comp hφ.tendsto_atTop
  have ht : Tendsto (blocks (n ∘ φ) (β ∘ φ) c) atTop (𝓝 A) := he
  refine ⟨φ,A,hφ,positive hp ht,he,fun s => ?_⟩
  obtain ⟨hu,hd⟩ := nonsingular hp ht s
  exact ⟨hu,hd,strong hp ht s⟩

end ChargeLimit.JointLaw
