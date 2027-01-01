import ChargeLimit.Plaquettes.Rate

/-! When does any diagonal subtraction give a distribution? Read both polynomial restrictions off the bare trajectory. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Contact (weight distributionAt Protected)
open Bulk (count)
open scoped SchwartzMap
variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {a β : ι → ℝ} {z : ι → ℂ}
  {R : ℝ} {c : SU2 → ℝ} {i j : Fin 4} {L : Ordered.Regulators}

def Tempered (l : Filter ι) (n : ι → ℕ+) (a β : ι → ℝ) (z : ι → ℂ) : Prop :=
  (∃ m : ℕ, Tendsto (fun r => sizeScale a β z r * a r ^ m) l (𝓝 0)) ∧
  (∃ j : ℕ, Tendsto (fun r => sizeScale a β z r * (2/((n r:ℝ)*a r))^j) l (𝓝 0))

theorem Path.moderate (p : Path l n a β c R) (z : ι → ℂ) (h : i ≠ j) :
    Contact.Moderate l n a (weight n a β c z i j) ↔ Tempered l n a β z := by
  refine and_congr (exists_congr fun m => p.rate z h ?_)
    (exists_congr fun m => p.rate z h ?_)
  · exact p.pos.mono fun _ hr => (pow_pos hr _).le
  filter_upwards [p.pos] with r hr
  positivity

theorem admits {n : ℕ → ℕ+} {a β : ℕ → ℝ} (p : Path atTop n a β c R) (z : ℕ → ℂ)
    (h : i ≠ j) :
    (∃ B, ∀ f, CauchySeq fun r =>
      Contact.subtract (distributionAt n a β c z i j) B r f) ↔ Tempered atTop n a β z :=
  ((p.exact β z i j).admits p.toScaling).trans (p.moderate z h)

theorem Path.subtract (p : Path l n a β c R) (h : i ≠ j) (ht : Tempered l n a β z) :
    Tendsto (Contact.subtract (distributionAt n a β c z i j) (weight n a β c z i j))
      l (𝓝 0) := by
  obtain ⟨⟨m,hm⟩,⟨k,hk⟩⟩ := (p.moderate z h).mpr ht
  exact (p.exact β z i j).subtracts p.toScaling hm hk

end ChargeLimit.Plaquettes
