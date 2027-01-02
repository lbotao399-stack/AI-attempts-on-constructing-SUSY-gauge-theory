import SelectedSector.PairedPlane

/-! A fixed-period variant of LatticeDag.BoundsSplit.cell_limit (Bounds.lean, lines 917–1027). The cutoff sequence, the period and the box are fixed before the estimates. Each full word has its own onset. Reuse Chess.one_cell without a bound uniform in the period. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr} {i N : ℕ}

open Function
variable {𝓥 : Finset Label} {k r J : ℕ} {δ ℓ K : ℝ} {c : ℕ → ℕ}

def cellMoves (D : Notes tr) (i : ℕ) (𝓥 : Finset Label) (δ ℓ : ℝ) (c : ℕ → ℕ) : Prop :=
  ∀ (q : Fin 4 → ℤ) (w : Word), (∀ p ∈ w, p.1 ∈ 𝓥) → Inside tr i δ w →
    let v := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => ℓ * q μ
    Inside tr i δ (w.map (shiftM v)) → ∀ᶠ n in atTop,
      wordVal D.R D.z i (c n) (w.map (shiftM v)) = wordVal D.R D.z i (c n) w

theorem cell_selected (hC : Conventions D) (hT : cellMoves D i 𝓥 δ ℓ c)
    (hP : pairedPlane D i δ c) (h𝓥 : ∀ V ∈ 𝓥, V ∈ D.G)
    (hθ : ∀ μ, ∀ V ∈ 𝓥, D.θ μ V ∈ 𝓥) (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (hH : 1 ≤ J) (hs : tr.side i = 2 * J * ℓ) (hK : 1 ≤ K)
    (hF : ∀ w, Filled 𝓥 k r δ ℓ δ (grid J) w →
      ∀ᶠ n in atTop, ‖wordVal D.R D.z i (c n) w‖ ≤ K ^ (2*J)^4)
    {w₀ : Word} (hw₀ : UnitWord 𝓥 k r δ (cell ℓ δ 0) w₀) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ‖wordVal D.R D.z i (c n) w₀‖ ≤ K + ε := by
  by_contra hcon
  rw [not_eventually] at hcon
  haveI := frequently_iff_neBot.1 hcon
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 {N | ¬‖wordVal D.R D.z i (c N) w₀‖ ≤ K + ε})
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have h𝒰' : ∀ᶠ N in (𝒰 : Filter ℕ), ¬‖wordVal D.R D.z i (c N) w₀‖ ≤ K + ε :=
    ((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self _)
  let l : Word → ℂ := fun w => limUnder (𝒰 : Filter ℕ) fun N => wordVal D.R D.z i (c N) w
  have conv : ∀ {B w}, B ⊆ grid J → Filled 𝓥 k r δ ℓ δ B w →
      Tendsto (fun N => wordVal D.R D.z i (c N) w) 𝒰 (𝓝 (l w)) := fun hB hw =>
    ultra_lim (h𝒰 (hF _ (hw.mono hB)))
  have lab : ∀ {B w}, Filled 𝓥 k r δ ℓ δ B w → ∀ p ∈ w, p.1 ∈ 𝓥 := fun hw p hp => by
    obtain ⟨_, _, h, _⟩ := hw.mem hp; exact h
  have chess : Chess D.θ 𝓥 k r J δ ℓ δ K fun w => ‖l w‖ := by
    refine ⟨hK, fun _ => norm_nonneg _, ?_, ?_, ?_, ?_, ?_, fun μ V hV => ⟨hθ μ V hV, hC.theta_theta μ V (h𝓥 V hV)⟩⟩
    · exact le_of_tendsto (conv (B := ∅) (by simp) Filled.nil).norm (Eventually.of_forall fun N => wordVal_nil _ _ _ _)
    · intro B hB w w' hw hp
      have hw' : Filled 𝓥 k r δ ℓ δ B w' := by
        obtain ⟨c, h1, h2⟩ := hw
        exact ⟨c, h1, by rw [← h2]; exact (Multiset.coe_eq_coe.2 hp).symm⟩
      refine tendsto_nhds_unique (conv hB hw).norm ((conv hB hw').norm.congr fun N => ?_)
      exact (hC.perm i (c N) (fun p hp => h𝓥 _ (lab hw p hp)) hp).symm
    · intro B q hB hB' w hw
      have hw' := hw.shift q
      have h := hT q w (lab hw) (inside hℓ.le hs hB hw) (inside hℓ.le hs hB' hw')
      exact congrArg _ (tendsto_nhds_unique (conv hB' hw')
        ((conv hB hw).congr' (h𝒰 (h.mono fun _ e => e.symm))))
    · intro μ A hA hA' a b ha hb
      have hr : ∀ {a}, Filled 𝓥 k r δ ℓ δ A a → ∀ {b}, Filled 𝓥 k r δ ℓ δ A b →
          Tendsto (fun N => wordVal D.R D.z i (c N) (reflW D.θ μ a ++ b)) 𝒰 (𝓝 (l (reflW D.θ μ a ++ b))) := by
        intro a ha b hb
        refine conv (B := A.image (flipCell μ) ∪ A) (Finset.union_subset (fun n hn => ?_) hA)
          ((ha.refl (hθ μ)).append hb ?_)
        · obtain ⟨n, hm, rfl⟩ := Finset.mem_image.1 hn
          have h1 := hA' n hm
          have h2 := mem_box.1 (hA hm)
          refine mem_box.2 fun ν => ?_
          have := h2 ν
          simp only [flipCell]
          split
          · next e => subst e; push_cast at this ⊢; omega
          · exact this
        · rw [Finset.disjoint_left]
          intro n hn hn'
          obtain ⟨n, hm, rfl⟩ := Finset.mem_image.1 hn
          have h1 := hA' _ hm
          have h2 := hA' _ hn'
          simp only [flipCell, if_true] at h2
          omega
      have half : ∀ {a}, Filled 𝓥 k r δ ℓ δ A a → (∀ p ∈ a, p.1 ∈ D.G) ∧ Inside tr i δ a ∧
          (∀ p ∈ a, ∀ x ∈ tsupport p.2, δ ≤ x μ) ∧ a.Pairwise (Sep δ) := fun ha =>
        ⟨fun p hp => h𝓥 _ (lab ha p hp), inside hℓ.le hs hA ha, fun p hp x hx => by
          obtain ⟨n, hn, -, hS⟩ := ha.mem hp
          have h1 := (hS hx μ).1
          have h2 : (0 : ℝ) ≤ n μ := by exact_mod_cast hA' n hn
          nlinarith, ha.sep hℓ.le hδ⟩
      have member : ∀ u ∈ [a,b], Filled 𝓥 k r δ ℓ δ A u := by
        intro u hu
        simp at hu
        rcases hu with rfl|rfl
        · exact ha
        · exact hb
      exact paired_schwarz h𝒰 hP μ (half ha) (half hb) fun u hu v hv =>
        hr (member u hu) (member v hv)
    · intro w hw
      exact le_of_tendsto (conv subset_rfl hw).norm (h𝒰 (hF _ hw))
  have h1 := chess.one_cell hH hw₀
  have h0 : ({0} : Finset (Fin 4 → ℤ)) ⊆ grid J := by
    intro n hn
    rw [Finset.mem_singleton.1 hn]
    refine mem_box.2 fun ν => ?_
    push_cast; simp only [Pi.zero_apply]; omega
  have h2 := (conv h0 (Filled.one hw₀)).norm.eventually (gt_mem_nhds (show ‖l w₀‖ < K + ε by linarith))
  obtain ⟨N,h3,h4⟩ := (h2.and h𝒰').exists
  exact h4 h3.le

#print axioms XuGap.SelectedSector.cellMoves
#print axioms XuGap.SelectedSector.cell_selected
end XuGap.SelectedSector
