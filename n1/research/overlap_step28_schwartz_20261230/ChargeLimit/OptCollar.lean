import ChargeLimit.TreeWilson

/-! A global one-sided logarithm estimate from the actual cutoff, including arbitrarily small positive values. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {c : SU2 → ℝ} (K : Force.Collar c) {β : ℝ}

open Set

def Supports (β : ℝ) :=
  ∀ g : SU2, 0 < K.k (Force.tr g) →
    Real.log (K.k (Force.tr g)) - Real.log (K.k 2) ≤ β/4 * (2 - Force.tr g)

lemma envelope :
    ∃ C : ℝ, ∀ g : SU2, K.k (Force.tr g) - K.k 2 ≤ C * (2 - Force.tr g) := by
  have hs := (contDiff_infty_iff_deriv.mp K.smooth).2.continuous
  obtain ⟨C,hc⟩ := (isCompact_Icc (a:=(-2:ℝ)) (b:=2)).exists_bound_of_continuousOn
    hs.continuousOn
  refine ⟨C,fun g => ?_⟩
  have h := abs_le.mp (Force.tr_bound g)
  have he := (convex_Icc (-2:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (K.d s).hasDerivWithinAt) hc (right_mem_Icc.mpr (by norm_num)) h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h.2),neg_sub] at he
  exact (le_abs_self _).trans he

theorem supports : ∀ᶠ β in atTop, Supports K β := by
  obtain ⟨C,hc⟩ := envelope K
  have hp := Tree.top K
  filter_upwards [eventually_ge_atTop (4*C / K.k 2)] with β hb
  intro g hg
  have h := Real.log_le_sub_one_of_pos (div_pos hg hp)
  rw [Real.log_div hg.ne' hp.ne'] at h
  have hl : C ≤ β / 4 * K.k 2 := by linarith [(div_le_iff₀ hp).mp hb]
  have he : 0 ≤ 2 - Force.tr g := sub_nonneg.mpr (abs_le.mp (Force.tr_bound g)).2
  apply h.trans
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right hl he,hc g]

theorem plane_reserve (h : Supports K β) (g : SU2) (hp : 0 < c g) :
    β * Force.energy g ≤
      2 * (Tree.logFace K β 2 - Tree.logFace K β (Force.tr g)) := by
  rw [K.eq] at hp
  unfold Tree.logFace Force.energy
  linarith [h g hp]

end ChargeLimit.Optimum
