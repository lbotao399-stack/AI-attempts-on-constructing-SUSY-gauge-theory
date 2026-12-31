import TargetReconstruction.MomentumFromLower.Nodes
import TargetReconstruction.Periodic.PointSupport
import TargetReconstruction.Periodic.ChainGeometry
import TargetReconstruction.Periodic.WordNNice
import GoT.Lib.Deriv

/-! # Support margins and Taylor estimates for translated words -/

namespace TargetReconstruction.Lower.Motion
open Filter Paper TargetReconstruction TargetReconstruction.Periodic TargetReconstruction.Words
open scoped Topology SchwartzMap
noncomputable section

variable {V : Type} {w u : Word V} {δ D : ℝ}

/-- Each support may grow by at most δ. -/
def NearField (δ : ℝ) (a b : V × Test) : Prop :=
  b.1 = a.1 ∧ ∀ x ∈ tsupport b.2, ∃ y ∈ tsupport a.2, dist x y ≤ δ

theorem same (hδ : 0 < δ) (a : V × Test) : NearField δ a a :=
  ⟨rfl, fun x hx => ⟨x,hx,by simpa using hδ.le⟩⟩

theorem diff (hδ : 0 < δ) (σ : Fin 4) (v : V) (f : Test) :
    NearField δ (v,f) (v,der σ f) :=
  ⟨rfl, fun x hx => ⟨x, SchwartzMap.tsupport_lineDerivOp_subset _ _ hx, by simpa using hδ.le⟩⟩

theorem moved (a : Space) (ha : ‖a‖ ≤ δ) (w : Word V) :
    List.Forall₂ (NearField δ) w (Point.move a w) := by
  rw [Point.move, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun e _ => ⟨rfl, fun x hx => ⟨x-a, Point.shift_mem hx, ?_⟩⟩
  simpa [dist_eq_norm] using ha

theorem moves_near (hδ : 0 < δ) (σ : Fin 4) (hu : u ∈ moves σ w) :
    List.Forall₂ (NearField δ) w u := by
  induction w generalizing u with
  | nil => simp [moves] at hu
  | cons e w ih =>
    obtain ⟨v,f⟩ := e
    rw [moves, List.mem_cons, List.mem_map] at hu
    rcases hu with rfl | ⟨u, hu, rfl⟩
    · exact .cons (diff hδ σ v f) (List.forall₂_same.mpr fun e _ => same hδ e)
    · exact .cons (same hδ _) (ih hu)

theorem room (h : Disjoined w) {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ i in atTop, Nice (d i) (3 * δ) w := by
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, w.Pairwise fun e f =>
      ∀ x ∈ tsupport e.2, ∀ y ∈ tsupport f.2, 3 * r ≤ ‖x - y‖ := by
    simp only [List.pairwise_iff_get, eventually_all]
    intro i j hij
    obtain ⟨a, ha, hs⟩ := (List.pairwise_iff_get.mp h.2 i j hij).exists_thickenings
      (h.1 _ (List.get_mem w i)).isCompact (isClosed_tsupport _)
    filter_upwards [Ioo_mem_nhdsGT (show 0 < a / 3 by positivity)] with r hr x hx y hy
    have hxy : a ≤ dist x y := le_of_not_gt fun ht =>
      Set.disjoint_left.mp hs (Metric.self_subset_thickening ha _ hx)
        (Metric.mem_thickening_iff.mpr ⟨y,hy,ht⟩)
    rw [← dist_eq_norm]
    linarith [hr.2]
  obtain ⟨δ, hs, hδ, h1⟩ := (hp.and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨δ,hδ,h1.le,?_⟩
  have hb : ∀ᶠ i in atTop, ∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ d i / 2 - 3 * δ := by
    apply (eventually_all_finite w.finite_toSet).mpr
    intro e he
    obtain ⟨B, hB⟩ := (h.1 e he).isCompact.isBounded.exists_norm_le
    filter_upwards [hd.eventually (eventually_ge_atTop (2 * B + 6 * δ))] with i hi x hx μ
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x μ).trans ((hB x hx).trans (by linarith))
  exact hb.mono fun _ hi => ⟨hi,hs⟩

theorem stable {A : Finset V} (hl : ∀ e ∈ w, e.1 ∈ A)
    (hn : Nice D (3 * δ) w) (hu : List.Forall₂ (NearField δ) w u) :
    (∀ e ∈ u, e.1 ∈ A) ∧ Nice D δ u := by
  let k (i : Fin u.length) : Fin w.length := ⟨i.val, hu.length_eq.symm ▸ i.isLt⟩
  have h (i : Fin u.length) : NearField δ (w.get (k i)) (u.get i) :=
    hu.get (k i).isLt i.isLt
  refine ⟨?_, ?_, List.pairwise_iff_get.mpr ?_⟩
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
    rw [(h i).1]
    exact hl _ (List.get_mem _ _)
  · intro e he x hx μ
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
    obtain ⟨y,hy,hxy⟩ := (h i).2 _ hx
    rw [dist_eq_norm] at hxy
    have hc := (PiLp.norm_apply_le (x-y) μ).trans hxy
    rw [PiLp.sub_apply, Real.norm_eq_abs] at hc
    linarith [abs_sub_abs_le_abs_sub (x μ) (y μ), hn.inside _ (List.get_mem w (k i)) y hy μ,
      norm_nonneg (x-y)]
  · intro i j hij x hx y hy
    obtain ⟨a,ha,hx'⟩ := (h i).2 _ hx
    obtain ⟨b,hb,hy'⟩ := (h j).2 _ hy
    have hs := List.pairwise_iff_get.mp hn.sep (k i) (k j) hij a ha b hb
    rw [← dist_eq_norm] at hs ⊢
    rw [dist_comm x a] at hx'
    linarith [dist_triangle4 a x y b]

def axis (σ : Fin 4) : Space := EuclideanSpace.single σ 1

def rem (σ : Fin 4) (f : Test) (t : ℝ) : Test :=
  (t : ℂ) • der σ f + ((-1 : ℂ) • f + shift (t • axis σ) f)

theorem combine {v : V} {f g l : Test} (hg : NearField δ (v,f) (v,g))
    (hl : NearField δ (v,f) (v,l)) (z : ℂ) : NearField δ (v,f) (v,z • g + l) := by
  refine ⟨rfl, fun x hx => ?_⟩
  rcases tsupport_add (fun x => z • g x) (⇑l) hx with h|h
  · exact hg.2 x (tsupport_smul_subset_right (fun _ => z) (⇑g) h)
  · exact hl.2 x h

theorem taylor (σ : Fin 4) (f : Test) (j : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ 1 → size j (rem σ f t) ≤ B * |t| ^ 2 := by
  choose C hC h using fun n => GoT.Deriv.second 0 n f (axis σ)
  let I := Finset.range (j+1)
  have h0 := Finset.sum_nonneg (s := I) fun n _ => hC n
  refine ⟨∑ n ∈ I, C n, h0, fun t ht => ?_⟩
  have he : rem σ f t = shift (t • axis σ) f - f + (t : ℂ) • der σ f := by
    unfold rem
    rw [neg_one_smul]
    abel
  rw [he]
  refine Seminorm.finset_sup_apply_le (mul_nonneg h0 (sq_nonneg _)) fun n hn => ?_
  exact (h n t ht).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ => hC k) hn) (sq_nonneg _))

end
end TargetReconstruction.Lower.Motion
