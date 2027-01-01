import ChargeLimit.JointLaw.Form

/-! Uniform spectral bounds on the physical six-plane matrix in the real Euclidean metric. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean dir rank vertices pivots square changeAt hit miss pivot)
open Haar (Edge Face)
open Plaquettes (rows marked marks frame axes place turn_cont move)
variable {N : ℕ+} {i j k d : Fin 4} {β r s t u A B C R : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)}
  {e f : Edge (N*2)} {σ : Equiv.Perm (Fin 4)} {p q : Face}
variable {W F G : Fan → ℝ} {X Y : Fan} {τ : ℝ}
open Plaquette (component)
open Plaquettes (deviation width spike)
variable {g h : SU2} {v : Fin 3 → ℝ}
variable {w : Face → ℝ}

open Matrix

theorem quadratic (β : ℝ) (hc : IsCutoff c) (y : Paper.Lattice (N*2)) (w : Face → ℝ) :
    w ⬝ᵥ (moment β c y *ᵥ w) = mean β c (observe (residual w 0) y) := by
  have he (p : Face) : Continuous (fun U => w p * observe (row w p) y U) :=
    continuous_const.mul (observe_cont (row_cont _ _) _)
  have ht := Plaquettes.sum β hc Finset.univ _ (fun p _ => he p)
  simp only [Plaquettes.const_mul,row_mean β hc] at ht
  have hf : observe (residual w 0) y = fun U => ∑ p, w p * observe (row w p) y U :=
    funext fun _ => expand w _
  rw [hf,ht,dotProduct]

structure Spectral (c : SU2 → ℝ) (R : ℝ) where
  threshold : ℝ
  large : 1 ≤ threshold
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  upper_pos : 0 < hi
  bound : ∀ {N : ℕ+} {β : ℝ}, 2 ≤ N.val → threshold ≤ β → Real.log β ≤ R * count N →
    ∀ (y : Paper.Lattice (N*2)) (w : Face → ℝ),
      lo * (∑ p, w p ^ 2) ≤ β * (w ⬝ᵥ (moment β c y *ᵥ w)) ∧
      β * (w ⬝ᵥ (moment β c y *ᵥ w)) ≤ hi * (∑ p, w p ^ 2)

theorem spectral (hc : IsCutoff c) (hR : 0 ≤ R) : Nonempty (Spectral c R) := by
  obtain ⟨E⟩ := expense hc
  obtain ⟨H⟩ := Plaquettes.fluctuations hc hR
  have hp := floor_pos E R
  have hu := H.upper_pos
  refine ⟨⟨max E.threshold H.threshold,E.large.trans (le_max_left _ _),
    floor E R / 6,6 * H.hi,by positivity,by positivity,?_⟩⟩
  intro N β hn hb hl y w
  rw [quadratic β hc]
  obtain ⟨he,hh⟩ := max_le_iff.mp hb
  exact ⟨coercive E hc hn he hR hl w 0 y,upper H hc hn hh hl w y⟩

end ChargeLimit.JointLaw
