import FixedWords.Selection
import LatticeDag.Split.Fields.Far
import Recon.Proof.LimitBox
import Recon.Proof.CutSmooth

/-! Pass the price to every limiting box, then to smooth cuts (Recon.Proof.LimitBox and CutSmooth). -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open scoped ContDiff SchwartzMap Topology Manifold
open Filter Function Metric GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes SchwartzKernel
open Recon.Smooth

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

theorem box_limits (hA : Basis R z D) : LimitBox R := fun s k V K hK ho => by
  have dis : ∀ i j, i < j → Disjoint (K i) (K j) := fun i j l => Set.disjoint_left.2 fun x hx hx' => lt_irrefl _ (ho i j l x hx x hx')
  obtain ⟨A, t, hA0, h⟩ := (windows_A hA V hK dis).sub s.hp s.hc
  obtain ⟨m, hm⟩ := sup_le_sn (V := E4) t
  refine ⟨m, A, fun f hf => ?_⟩
  have of : TimeOrdered f := ⟨fun j => (hK j).of_isClosed_subset (isClosed_tsupport _) (hf j), fun i j l x hx y hy => ho i j l x (hf i hx) y (hf j hy)⟩
  obtain ⟨b, h1, h2⟩ := iterLim_S s V of
  have le : semi t f ≤ ∏ j, sn m (f j) := Finset.prod_le_prod (fun j _ => apply_nonneg _ _) fun j _ => hm _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le hA0)
  refine le_of_tendsto h2.norm ?_
  filter_upwards [h1, h] with i hb hi
  refine le_of_forall_pos_le_add fun η hη => ?_
  exact le_of_tendsto hb.norm (hi.1 f hf η hη)

theorem near_box (hA : Basis R z D) (s : Selection R) {k : ℕ} (V : Fin k → Label) {f : Fin k → Test} (hf : TimeOrdered f) :
    ∃ (W : Multil k) (m : ℕ) (δ : ℝ), BddBy W m ∧ 0 < δ ∧ ∀ g : Fin k → Test, (∀ j, tsupport (g j) ⊆ cthickening δ (tsupport (f j))) → W g = s.S k V g := by
  obtain ⟨δ, hδ, ho⟩ := exists_margin (K := fun j => tsupport (f j)) (fun j => hf.1 j) hf.2
  choose χ h1 h2 using fun j => exists_cutoff (hf.1 j) hδ
  have cK : ∀ j, IsCompact (cthickening δ (tsupport (f j))) := fun j => (hf.1 j).isCompact.cthickening
  obtain ⟨m, C, hb⟩ := box_limits hA s k V _ cK ho
  have of : ∀ g : Fin k → Test, (∀ j, tsupport (g j) ⊆ cthickening δ (tsupport (f j))) → TimeOrdered g := fun g hg =>
    ⟨fun j => (cK j).of_isClosed_subset (isClosed_tsupport _) (hg j), fun i j l x hx y hy => ho i j l x (hg i hx) y (hg j hy)⟩
  have hm := limitMulti (R := R) s k
  obtain ⟨W, m', hW, e⟩ := extend_of (s.S k V) _ C m χ h1 hb (fun g a x x' h h' => hm.addR V g a x x' (of _ h) (of _ h')) fun g a c x h => hm.smulR V g a c x (of _ h)
  exact ⟨W, m', δ / 2, hW, half_pos hδ, fun g hg => e g fun j x hx => h2 j x (hg j (subset_tsupport _ hx))⟩

theorem smooth_cut (hA : Basis R z D) : CutSmooth R := by
  intro s k V f hf j n
  obtain ⟨W, m, δ, hW, hδ, e⟩ := near_box hA s V hf
  have sm : ContDiffAt ℝ ∞ (fun t : ℝ => W (cut j (t • n) f)) 0 := (contDiff_infty.2 fun N => cut_contDiff hW j n N f).contDiffAt
  refine sm.congr_of_eventuallyEq ?_
  have nb : ∀ᶠ t : ℝ in 𝓝 0, |t| * ‖n‖ ≤ δ := by
    have : Continuous fun h : ℝ => |h| * ‖n‖ := by fun_prop
    exact (this.tendsto' 0 0 (by simp)).eventually_le_const hδ
  filter_upwards [nb] with t ht
  refine (e _ fun i => ?_).symm
  unfold Recon.Smooth.cut
  split_ifs with h
  · intro x hx
    rw [tsupport_shiftT] at hx
    refine closedBall_subset_cthickening (show x - t • n ∈ tsupport (f i) from hx) δ ?_
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel, norm_smul]; exact ht
  · exact self_subset_cthickening _

end FixedWords

#print axioms FixedWords.box_limits
#print axioms FixedWords.near_box
#print axioms FixedWords.smooth_cut
