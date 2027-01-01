import ChargeLimit.OrbitPatch.Budget

/-! When one link changes, a plaquette changes by at most four times the maximum displacement. This holds for aliased edges too. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.OrbitPatch

open Haar (Links law Edge)
open Force (chord)
open Bulk (count rotations bump)
variable {N : ℕ+} {r s t β δ R L : ℝ} {g h : Links (Lattice N)}
  {V W : GaugeField N} {a b u v : SU2} {f k : GaugeField N → ℝ}
open Force (loop tr energy faces)
open TreeHaar (fill Free)
variable {c : SU2 → ℝ} {U Y : GaugeField (N*2)} {p : Force.Face N} {F : Links (Free N)}

lemma loop_dist (p : Force.Face N) (h : dist U Y ≤ r) : dist (loop p U) (loop p Y) ≤ 4*r := by
  have h₁ (e : Edge (N*2)) := (dist_le_pi_dist U Y e).trans h
  rw [loop,loop,plaquette,plaquette]
  exact (pair ..).trans ((add_le_add ((pair ..).trans (add_le_add (h₁ _) (h₁ _)))
    ((inv ..).trans ((pair ..).trans (add_le_add (h₁ _) (h₁ _))))).trans_eq (by ring))

lemma trace_dist (a b : SU2) : dist (tr a) (tr b) ≤ 2 * dist a b := by
  have hh := Force.trace_est (a.val-b.val)
  rw [Matrix.trace_sub,Complex.sub_re] at hh
  rw [Real.dist_eq]
  change _ ≤ 2 * dist a.val b.val
  rwa [dist_eq_norm]

lemma energy_le (a b : SU2) : energy b ≤ energy a + dist a b := by
  have hh := trace_dist a b
  rw [Real.dist_eq] at hh
  rw [energy,energy]
  linarith only [(abs_le.mp hh).2]

lemma lipschitz (hc : IsCutoff c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b, c a ≤ c b + K * dist a b := by
  obtain ⟨k,hk,he⟩ := hc.smooth
  obtain ⟨K,hK⟩ := hk.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_Icc (𝕜:=ℝ) (-2:ℝ) 2) isCompact_Icc
  refine ⟨(K:ℝ)*2,by positivity,fun a b => ?_⟩
  have hh := hK.dist_le_mul _ (abs_le.mp (Force.tr_bound a)) _ (abs_le.mp (Force.tr_bound b))
  have hd := hh.trans (mul_le_mul_of_nonneg_left (trace_dist a b) K.property)
  rw [Real.dist_eq,← mul_assoc] at hd
  rw [he,he]
  exact sub_le_iff_le_add'.mp (le_of_abs_le hd)

end ChargeLimit.OrbitPatch
