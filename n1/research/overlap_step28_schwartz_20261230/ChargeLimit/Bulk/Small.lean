import ChargeLimit.Bulk.Integrate
import ChargeLimit.LaplaceWeight
import ChargeLimit.ContactPositive
import ChargeLimit.SignedLaw

/-! An actual fine-field cube on a prescribed coarse fiber. All plaquettes remain in a fixed cutoff collar. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open LocalHaar (Space put)
open TreeHaar (Free fill)
open Force (chord faces)
open Fluctuation (pf)
variable {N : ℕ+} {β r s t a b d k u l : ℝ} {c : SU2 → ℝ} {V : GaugeField N}
  {U : GaugeField (N*2)} {F : Links (Free N)} {A : Tree.Links N} {W : LocalHaar.Window}

lemma face_count (N : ℕ+) : (faces N).card = 96 * count N := by
  rw [Force.faces,Finset.card_filter]
  have h : (∑ i : Fin 4, ∑ j : Fin 4, if i < j then 1 else (0:ℕ)) = 6 := by decide
  simp only [Force.Face,Fintype.sum_prod_type,h,Finset.sum_const,Finset.card_univ,
    TreeHaar.card_sites,smul_eq_mul,count,PNat.mul_coe]
  norm_num
  ring

lemma collar (hc : IsCutoff c) :
    ∃ d l : ℝ, 0 < d ∧ 0 < l ∧ ∀ g : SU2, chord g ≤ d → l ≤ c g := by
  have hv := hc.continuous.tendsto 1
  have hl := half_pos hc.one
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp (hv (lt_mem_nhds (half_lt_self hc.one)))
  refine ⟨d/2,c 1/2,half_pos hd,hl,fun g hg => le_of_lt (h ?_)⟩
  rw [mem_ball]
  change dist g.val (1:Tree.Mat) < d
  rw [dist_eq_norm]
  exact hg.trans_lt (half_lt_self hd)

lemma fine_cube (hr : 0 < r) (hv : ∀ e, chord (V e) ≤ r)
    (hf : F ∈ Laplace.cap 1 r) (e : Edge (N*2)) : chord (fill V F e) ≤ r := by
  rcases TreeHaar.cases_edge e with ⟨p,rfl⟩|⟨p,rfl⟩|⟨p,rfl⟩
  · rw [TreeHaar.branch_fill,Forest.su.unit]
    exact hr.le
  · rw [TreeHaar.last]
    exact hv _
  rw [TreeHaar.free]
  exact ((Laplace.cap_one hr).mp hf p).le

lemma small_loop (h : ∀ e, chord (U e) ≤ r) (p : Force.Face N) :
    chord (Force.loop p U) ≤ 4*r := by
  rw [Force.loop,Paper.plaquette]
  refine (Forest.su.mul ..).trans ?_
  rw [Forest.su.inv]
  exact (add_le_add ((Forest.su.mul ..).trans (add_le_add (h _) (h _)))
    ((Forest.su.mul ..).trans (add_le_add (h _) (h _)))).trans_eq (by ring)

end ChargeLimit.Bulk
