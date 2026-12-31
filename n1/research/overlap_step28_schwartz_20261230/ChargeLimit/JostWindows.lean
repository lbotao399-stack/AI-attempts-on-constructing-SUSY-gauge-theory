import ChargeLimit.WedgeRegions
import ChargeLimit.PacketSchwartz

/-! Independent compactly supported positive unit-mass tests in
each slot. Their product shrinks in the sup distance. -/
noncomputable section
open Paper Filter MeasureTheory Metric Complex
open scoped Topology
namespace ChargeLimit.Wedge
open Ordered
variable {k : ℕ}

def bump (x : X) (n : ℕ) : ContDiffBump x where
  rIn := node n / 2
  rOut := node n
  rIn_pos := half_pos (node_pos _)
  rIn_lt_rOut := half_lt_self (node_pos _)

def probe (x : X) (n : ℕ) : Test :=
  (((bump x n).hasCompactSupport_normed (μ:=volume)).comp_left
    (g:=Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ((bump x n).contDiff_normed (μ:=volume)))

lemma probe_apply (x : X) (n : ℕ) (y : X) :
    probe x n y = ((bump x n).normed volume y:ℂ) := rfl

lemma probe_support {x y : X} {n : ℕ} (h : y ∈ tsupport (probe x n)) :
    ‖y-x‖ ≤ node n := by
  have hs : y ∈ tsupport ((bump x n).normed volume) :=
    closure_mono (fun z (hz : probe x n z ≠ 0) => show (bump x n).normed volume z ≠ 0 by
      rw [probe_apply] at hz; exact ofReal_ne_zero.mp hz) h
  rw [ContDiffBump.tsupport_normed_eq,mem_closedBall,dist_eq_norm] at hs
  exact hs

def probes (x : Points k) (n : ℕ) (i : Fin k) := probe (x i) n

lemma probes_rev (x : Points k) (n : ℕ) :
    probes (rev x) n = rev (probes x n) := rfl

lemma unit_mass (x : Points k) (n : ℕ) : (∫ y, packet (probes x n) y) = 1 := by
  unfold packet
  rw [volume_pi,integral_fintype_prod_eq_prod (fun i => ⇑(probes x n i))]
  simp [probes,probe_apply,integral_complex_ofReal,ContDiffBump.integral_normed]

lemma unit_norm_mass (x : Points k) (n : ℕ) : (∫ y, ‖packet (probes x n) y‖) = 1 := by
  simp only [packet,norm_prod]
  rw [volume_pi,integral_fintype_prod_eq_prod (fun i y => ‖probes x n i y‖)]
  simp [probes,probe_apply,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (ContDiffBump.nonneg_normed _ _),ContDiffBump.integral_normed]

lemma probes_near (x : Points k) {n : ℕ} {y : Points k}
    (hy : packet (probes x n) y ≠ 0) : dist y x ≤ node n := by
  rw [dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (node_pos n).le).mpr fun i =>
    probe_support (subset_tsupport _ ((Finset.prod_ne_zero_iff.mp hy) i (Finset.mem_univ _)))

lemma probes_apart {x : Points k} {b : Bool} (hx : x ∈ region k b) :
    ∀ᶠ n in atTop, ∀ i j, i < j → ∀ u ∈ tsupport (probes x n i),
      ∀ v ∈ tsupport (probes x n j), lorentzForm (u-v) (u-v) < 0 := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp ((region_open k b).mem_nhds hx)
  filter_upwards [(node_tendsto.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hr)]
    with n hn
  intro i j hij u hu v hv
  let y : Points k := fun p => if p = i then u else if p = j then v else x p
  have hy : y ∈ closedBall x r := by
    rw [mem_closedBall,dist_eq_norm]
    refine le_trans ((pi_norm_le_iff_of_nonneg (node_pos n).le).mpr ?_) hn.le
    intro p
    by_cases hp : p = i
    · subst p
      simpa [y] using probe_support hu
    by_cases hq : p = j
    · subst p
      simpa [y,hp] using probe_support hv
    simp [y,hp,hq,(node_pos n).le]
  simpa [y,hij.ne'] using separated (hs hy) hij

end ChargeLimit.Wedge
