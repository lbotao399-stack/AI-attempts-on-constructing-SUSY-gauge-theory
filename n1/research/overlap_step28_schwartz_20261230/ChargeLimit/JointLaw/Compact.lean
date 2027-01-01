import ChargeLimit.JointLaw.Entry

/-! A common subsequence for all real color contractions. Every cluster value is strictly positive definite. -/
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

def blocks (n : ℕ → ℕ+) (β : ℕ → ℝ) (c : SU2 → ℝ) (r : ℕ) := normalized (n r) (β r) c

theorem compact (h : Path atTop n a β c R) :
    ∃ (φ : ℕ → ℕ) (A : Matrix Face Face ℝ), StrictMono φ ∧
      Tendsto (blocks n β c ∘ φ) atTop (𝓝 A) := by
  obtain ⟨H⟩ := Plaquettes.fluctuations h.cutoff h.nonneg
  let J := Icc (-H.hi) H.hi
  let K := univ.pi (fun _ : Face => univ.pi (fun _ : Face => J))
  have hk : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have ht : ∀ᶠ r in atTop, (blocks n β c r : Face → Face → ℝ) ∈ K := by
    filter_upwards [Plaquettes.two h.toScaling,h.coupling.eventually
      (eventually_ge_atTop H.threshold),h.growth] with r hn hb hl
    intro p _ q _
    exact abs_le.mp (scaled_entries H h.cutoff hn hb hl p q)
  obtain ⟨G,_,φ,hφ,he⟩ := IsCompact.tendsto_subseq' (X:=Face → Face → ℝ)
    hk (x:=blocks n β c) ht.frequently
  exact ⟨φ,G,hφ,he⟩

theorem limit_bounds (H : Spectral c R) (h : Path atTop n a β c R)
    (ht : Tendsto (blocks n β c) atTop (𝓝 A)) (w : Face → ℝ) :
    H.lo * (∑ p, w p ^ 2) ≤ w ⬝ᵥ (A *ᵥ w) ∧
    w ⬝ᵥ (A *ᵥ w) ≤ H.hi * (∑ p, w p ^ 2) := by
  have he : ∀ᶠ r in atTop, H.lo * (∑ p, w p ^ 2) ≤ w ⬝ᵥ (blocks n β c r *ᵥ w) ∧
      w ⬝ᵥ (blocks n β c r *ᵥ w) ≤ H.hi * (∑ p, w p ^ 2) := by
    filter_upwards [Plaquettes.two h.toScaling,h.coupling.eventually
      (eventually_ge_atTop H.threshold),h.growth] with r hn hb hl
    rw [blocks,normalized,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
    exact H.block_bound h.cutoff hn hb hl w
  exact ⟨ge_of_tendsto (form_limit ht w) (he.mono fun _ hr => hr.1),
    le_of_tendsto (form_limit ht w) (he.mono fun _ hr => hr.2)⟩

end ChargeLimit.JointLaw
