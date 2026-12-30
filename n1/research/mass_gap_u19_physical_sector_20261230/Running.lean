import PhysicalSector.Distances
import PhysicalSector.Diagonal

/-! One subsequence for all 4 × 6 × 6 complex entries.
The estimate is supplied by the reconstructed reflected words. -/

noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag.FieldNodes
open scoped Topology ComplexConjugate
namespace PhysicalSector

variable {P : Points} {σ : Label → Label} {v : Vacua}

def PairEstimate (v : Vacua) (P : Points) (σ : Label → Label) : Prop :=
  ∀ (B : Fin 2 → Label) (x y : ℝ), x < y → ∀ (z c : ℂ) (t : ℕ),
    Integrable (fun a => ‖z * v.W a 2 B (along x y) - c‖^2) v.μ ∧
    (∫ a, ‖z * v.W a 2 B (along x y) - c‖^2 ∂v.μ) ≤
      ‖z‖^2 * (P 4 (reflected Zero.refl (apart t x y)) (reflected σ B)).re + ‖c‖^2 -
      2 * (z * P 2 (positions x y) B * conj c).re

set_option maxHeartbeats 800000 in
theorem running {tr : Trajectory} {R : Renormalization tr}
    (lim : IsLatticeLimit R v) (hw : ∀ᵐ a ∂v.μ, Wightman (v.T a))
    (est : PairEstimate v P σ) (h : MixedRunning P σ) :
    ∀ᵐ a ∂v.μ, LogRunning (v.T a) := by
  obtain ⟨V, r, s, M, hV, hr, hs, h0, h1, ratio, det, comm, test⟩ := h
  let x n i := firstTime (r n) i
  let y n i := lastTime (r n) (s n) i
  let z n (j : Fin 4 × Fin 6 × Fin 6) :=
    leg (distance (r n) (s n) j.1) j.2.1 * leg (distance (r n) (s n) j.1) j.2.2
  let B (j : Fin 4 × Fin 6 × Fin 6) := ![V j.2.1, V j.2.2]
  let c (j : Fin 4 × Fin 6 × Fin 6) := target M j.1 j.2.1 j.2.2
  let f (n : ℕ) (j : Fin 4 × Fin 6 × Fin 6) (a : v.Λ) :=
    z n j * v.W a 2 (B j) (along (x n j.1) (y n j.1))
  have bound t n j := est (B j) (x n j.1) (y n j.1)
    (time_lt (hr n).1 (hs n).1 _) (z n j) (c j) t
  have small (j : Fin 4 × Fin 6 × Fin 6) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ _t : ℕ in atTop, ∀ᶠ n in atTop, (∫ a, ‖f n j a - c j‖^2 ∂v.μ) < ε := by
    obtain ⟨h2, b, h4, hb⟩ := test j.1 j.2.1 j.2.2
    filter_upwards [clustered (fun _ => h2) h4 hb he] with t ht
    exact ht.mono fun n hn => (bound t n j).2.trans_lt hn
  obtain ⟨_, u, _, hu, good⟩ := diagonal (fun _ => f) c (fun t n j => (bound t n j).1) small
  filter_upwards [good, hw, lim.continues, lim.dim] with a conv w cont dim
  have read (p) : v.read a (V p) ∈ (v.T a).dim 6 := by
    rw [dim]
    exact ⟨V p, hV p, rfl⟩
  have con (p q) : Continues (v.T a) ![v.read a (V p), v.read a (V q)]
      (v.W a 2 ![V p, V q]) := by
    have h := cont 2 ![V p, V q]
    have e : (fun j => v.read a (![V p, V q] j)) = ![v.read a (V p), v.read a (V q)] := by
      funext j
      fin_cases j <;> rfl
    rwa [e] at h
  exact running_of_raw w read con (r := r ∘ u) (s := s ∘ u) (fun n => hr (u n))
    (fun n => hs (u n)) (h0.comp hu) (h1.comp hu) (ratio.comp hu) det comm
    (fun i p q => conv (i, p, q))

#print axioms PhysicalSector.PairEstimate
#print axioms PhysicalSector.running
end PhysicalSector
