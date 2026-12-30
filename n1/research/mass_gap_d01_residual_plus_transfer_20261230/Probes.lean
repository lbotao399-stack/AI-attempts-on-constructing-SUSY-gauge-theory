import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Filter.Curry
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

/-! Uniform detection by a pointwise separating family. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {ι J : Type*} {l : Filter ι} {d : ℕ}
/-- Probe values on the fixed basis. The test index need not range
over a finite set. -/
def readout (v x : Fin d → ℂ) : ℂ := ∑ k, x k * v k

theorem readout_smul (v x : Fin d → ℂ) (z : ℂ) :
    readout v (z • x) = z * readout v x := by
  simp only [readout, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem readout_tendsto {V X : ι → Fin d → ℂ} {v x : Fin d → ℂ}
    (hV : ∀ k, Tendsto (fun i => V i k) l (𝓝 (v k))) (hX : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => readout (V i) (X i)) l (𝓝 (readout v x)) :=
  tendsto_finset_sum _ fun k _ => (tendsto_pi_nhds.1 hX k).mul (hV k)

/-- At each unit direction one fixed probe suffices in a neighborhood.
Compactness allows the multiplier and the tail to work for all directions.
No bound is needed uniformly over the probe index. -/
theorem detection {A : ι → J → Fin d → ℂ} {L : J → Fin d → ℂ}
    (h : ∀ j k, Tendsto (fun i => A i j k) l (𝓝 (L j k)))
    (sep : ∀ x, (∀ j, readout (L j) x = 0) → x = 0)
    {b : ι → J → ℂ} (hb : ∀ j, ∃ M, ∀ᶠ i in l, ‖b i j‖ ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in l, ∀ x : Fin d → ℂ, ‖x‖ = 1 →
      ∃ j, ‖b i j‖ < B * ‖readout (A i j) x‖ := by
  let S := Metric.sphere (0 : Fin d → ℂ) 1
  let m := (atTop : Filter ℝ) ×ˢ l
  let P := fun p : (ℝ × ι) × (Fin d → ℂ) =>
    ∃ j, ‖b p.1.2 j‖ < p.1.1 * ‖readout (A p.1.2 j) p.2‖
  have hs : ∀ x ∈ S, {p | P p} ∈ m ×ˢ 𝓝 x := by
    intro x hx
    have hx' : x ≠ 0 := by
      intro e
      simp [S, e] at hx
    obtain ⟨j, hj⟩ := not_forall.1 (mt (sep x) hx')
    let a := ‖readout (L j) x‖ / 2
    have ha : 0 < a := half_pos (norm_pos_iff.2 hj)
    obtain ⟨M, hM⟩ := hb j
    have first : Tendsto (@Prod.fst (ℝ × ι) (Fin d → ℂ)) (m ×ˢ 𝓝 x) m :=
      tendsto_fst
    have ht : Tendsto (fun p : (ℝ × ι) × (Fin d → ℂ) => p.1.1)
        (m ×ˢ 𝓝 x) atTop :=
      (tendsto_fst (f := (atTop : Filter ℝ)) (g := l)).comp first
    have hi : Tendsto (fun p : (ℝ × ι) × (Fin d → ℂ) => p.1.2)
        (m ×ˢ 𝓝 x) l :=
      (tendsto_snd (f := (atTop : Filter ℝ)) (g := l)).comp first
    have hv := readout_tendsto (d := d) (l := m ×ˢ 𝓝 x) (X := Prod.snd)
        (x := x) (v := L j) (V := fun p => A p.1.2 j)
        (fun k => (h j k).comp hi) (tendsto_snd (f := m) (g := 𝓝 x))
    change ∀ᶠ p in m ×ˢ 𝓝 x, P p
    filter_upwards [hv.norm.eventually_const_lt (half_lt_self (norm_pos_iff.2 hj)),
      ht.eventually (eventually_gt_atTop (M / a)), ht.eventually (eventually_gt_atTop 0),
      hi.eventually hM] with p hp ht' hp0 hM'
    exact ⟨j, hM'.trans_lt (((div_lt_iff₀ ha).1 ht').trans
      (mul_lt_mul_of_pos_left hp hp0))⟩
  have key : ∀ᶠ p in m ×ˢ 𝓝ˢ S, P p :=
    (isCompact_sphere (0 : Fin d → ℂ) 1).mem_prod_nhdsSet_of_forall (l := m) hs
  have tail : ∀ᶠ p in m, ∀ x ∈ S, P (p, x) := key.curry.mono fun _ t => t.self_of_nhdsSet
  obtain ⟨B, hB, h'⟩ := ((eventually_gt_atTop (0 : ℝ)).and tail.curry).exists
  exact ⟨B, hB, h'.mono fun i hi x hx => hi x (by simpa [S] using hx)⟩

#print axioms MassLift.readout
#print axioms MassLift.readout_smul
#print axioms MassLift.readout_tendsto
#print axioms MassLift.detection

end MassLift
end
