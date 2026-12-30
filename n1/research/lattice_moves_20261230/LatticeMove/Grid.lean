import LatticeDag.Shift
import LatticeMove.Correlation

/-!
# The leaf `GridTranslation`

The scalar `z` that the notes subtract is free data in `Notes`. So the leaf is proved from `Grid.sites` and from the
invariance of `z` under the same translations. For the mean value as scalar this is a theorem.
-/

open XuGap.ActualFiniteSU2OverlapU01 LatticeGap GoT LatticeDag.BoundsSplit
open Filter
noncomputable section
namespace LatticeMove

variable {tr : Trajectory}

/-- Products of fields minus any scalar with the same invariance. -/
theorem wordVal_translate (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (i N : ℕ) (d : Fin 4 → ℤ) (w : Word)
    (hf : ∀ p ∈ w, InBox tr i p.2) (hg : ∀ p ∈ w, InBox tr i (shiftT (latticeVec tr N d) p.2))
    (hz : ∀ p ∈ w, z i N p.1 (shiftT (latticeVec tr N d) p.2) = z i N p.1 p.2) :
    wordVal R z i N (w.map (shiftM (latticeVec tr N d))) = wordVal R z i N w := by
  unfold wordVal
  conv_rhs => rw [← (translate d).expect_move]
  congr 1
  funext U
  unfold wordObs
  rw [map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  simp only [Function.comp_apply, shiftM, map_sub, AlgHom.commutes, hz p hp]
  rw [smear_translate R i N p.1 d (fun x => rfl) (hf p hp) (hg p hp) U]

theorem inBox_of_inside {i : ℕ} {δ : ℝ} (hδ : 0 < δ) {w : Word} (h : Inside tr i δ w) {p : Mark} (hp : p ∈ w) :
    InBox (massless tr) i p.2 := fun x hx μ => by
  have := h p hp x hx μ
  change |x μ| < tr.side i / 2
  linarith

/-- A vector of the coarse grid is a lattice vector as soon as the spacing divides `a₀`. -/
theorem gridVec_eq (D : Notes tr) {N k : ℕ} (hk : D.a₀ = k * tr.a N) (q : Fin 4 → ℤ) :
    gridVec D q = latticeVec (massless tr) N fun μ => k * q (μ + 1) := by
  ext μ
  change D.a₀ * q μ = tr.a N * ((k * q (μ - 1 + 1) : ℤ) : ℝ)
  rw [hk, sub_add_cancel]; push_cast; ring

/-- **The leaf B3** for every scalar with the same invariance. -/
theorem gridTranslation (D : Notes tr) (hG : ∀ᶠ N in atTop, ∃ q : ℕ, D.a₀ = q * tr.a N) (hz : ScalarTranslation D) :
    GridTranslation D := by
  filter_upwards [hz] with i hi 𝓥 δ q h𝓥 hδ
  have h1 : ∀ᶠ N in atTop, ∀ V ∈ 𝓥, ∀ f : Test, Inside tr i δ [(V, f)] → Inside tr i δ [shiftM (gridVec D q) (V, f)] →
      D.z i N V (shiftT (gridVec D q) f) = D.z i N V f :=
    (Filter.eventually_all_finset 𝓥).2 fun V hV => hi V (h𝓥 V hV) δ q hδ
  filter_upwards [h1, hG] with N h2 ⟨k, hk⟩ w hw hin hin'
  have e := gridVec_eq D hk q
  change Inside tr i δ (w.map (shiftM (gridVec D q))) at hin'
  change wordVal D.R D.z i N (w.map (shiftM (gridVec D q))) = _
  have m : ∀ p ∈ w, shiftM (gridVec D q) p ∈ w.map (shiftM (gridVec D q)) := fun p hp => List.mem_map_of_mem hp
  rw [e]
  refine wordVal_translate D.R D.z i N _ w (fun p hp => inBox_of_inside hδ hin hp)
    (fun p hp => ?_) fun p hp => ?_
  · rw [← e]; exact inBox_of_inside hδ hin' (m p hp)
  · rw [← e]
    exact h2 p.1 (hw p hp) p.2 (fun r hr => by rw [List.mem_singleton.1 hr]; exact hin p hp)
      fun r hr => by rw [List.mem_singleton.1 hr]; exact hin' _ (m p hp)

/-- **The leaf that `final_of_leaves` asks for**: words without a subtraction, from the clause `Grid`. -/
theorem gridTranslation_raw (D : Notes tr) (hG : Grid D) : GridTranslation D.raw :=
  gridTranslation D.raw hG.sites (Filter.Eventually.of_forall fun _ _ _ _ _ _ => Filter.Eventually.of_forall fun _ _ _ _ => rfl)

/-- The exact mean value satisfies the condition on the scalar. -/
theorem scalarTranslation_mean (D : Notes tr) (hG : Grid D)
    (hz : ∀ i N V f, D.z i N V f = expect (tr.β i N) 0 (D.R.smear i N V f)) : ScalarTranslation D := by
  refine Filter.Eventually.of_forall fun i V _ δ q hδ => ?_
  filter_upwards [hG.sites] with N ⟨k, hk⟩ f hf hg
  rw [hz, hz]
  refine mean_translate D.R i N V _ (fun x => by rw [gridVec_eq D hk q]; rfl) (inBox_of_inside hδ hf (List.mem_singleton_self _))
    (inBox_of_inside hδ hg (List.mem_singleton_self _)) _ _

end LatticeMove
