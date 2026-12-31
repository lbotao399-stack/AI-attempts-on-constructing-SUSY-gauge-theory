import MassBridge.PairTest

/-! Adapt the ultralimit argument of LatticeDag.BoundsSplit.cell_limit to massive ordered cells, using only two-row positivity. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}

theorem ordered_cell {D : Notes tr} (hG : 0 < D.a₀) (hC : Conventions D) (hT : MassTranslation D)
    (hP : PairPositive D) (hF : FilledMass D) (𝓥 : Finset Label) (k m : ℕ) (δ : ℝ)
    (h𝓥 : ∀ V ∈ 𝓥, V ∈ D.G) (hθ : ∀ μ, ∀ V ∈ 𝓥, D.θ μ V ∈ 𝓥) (hm : 0 < m) (hδ : 0 < δ) :
    ∃ (K : ℝ) (r : ℕ), 1 ≤ K ∧ ∀ᶠ i in atTop, ∀ H : ℕ, 1 ≤ H → tr.side i = 2 * H * (2 * m * D.a₀) →
      ∀ w, UnitWord 𝓥 k r δ (cell (2 * m * D.a₀) δ 0) w → ∀ᶠ N in atTop, ‖massWord D i N w‖ ≤ K + 1 := by
  obtain ⟨K, r, hK, hF⟩ := hF 𝓥 k m δ h𝓥 hm hδ
  refine ⟨K, r, hK, ?_⟩
  filter_upwards [hT, hP, hF] with i hT hP hF H hH hs w₀ hw₀
  have hℓ : 0 < 2 * m * D.a₀ := by positivity
  set ℓ := 2 * m * D.a₀ with hℓd
  by_contra hcon
  rw [not_eventually] at hcon
  haveI := frequently_iff_neBot.1 hcon
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 {N | ¬‖massWord D i N w₀‖ ≤ K + 1})
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have h𝒰' : ∀ᶠ N in (𝒰 : Filter ℕ), ¬‖massWord D i N w₀‖ ≤ K + 1 :=
    ((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self _)
  let l : Word → ℂ := fun w => limUnder (𝒰 : Filter ℕ) fun N => massWord D i N w
  have conv : ∀ {B w}, B ⊆ grid H → Filled 𝓥 k r δ ℓ δ B w →
      Tendsto (fun N => massWord D i N w) 𝒰 (𝓝 (l w)) := fun hB hw =>
    ultra_lim (h𝒰 ((hF H hs).mono fun N h => h _ (hw.mono hB)))
  have lab : ∀ {B w}, Filled 𝓥 k r δ ℓ δ B w → ∀ p ∈ w, p.1 ∈ 𝓥 := fun hw p hp => by
    obtain ⟨_, _, h, _⟩ := hw.mem hp; exact h
  have chess : Chess D.θ 𝓥 k r H δ ℓ δ K fun w => ‖l w‖ := by
    refine ⟨hK, fun _ => norm_nonneg _, ?_, ?_, ?_, ?_, ?_, fun μ V hV => ⟨hθ μ V hV, hC.theta_theta μ V (h𝓥 V hV)⟩⟩
    · exact le_of_tendsto (conv (B := ∅) (by simp) Filled.nil).norm (Eventually.of_forall fun N => mass_empty _ _ _)
    · intro B hB w w' hw hp
      have hw' : Filled 𝓥 k r δ ℓ δ B w' := by
        obtain ⟨c, h1, h2⟩ := hw
        exact ⟨c, h1, by rw [← h2]; exact (Multiset.coe_eq_coe.2 hp).symm⟩
      refine tendsto_nhds_unique (conv hB hw).norm ((conv hB hw').norm.congr fun N => ?_)
      exact (mass_perm hC i N (fun p hp => h𝓥 _ (lab hw p hp)) hp).symm
    · intro B q hB hB' w hw
      have e : (fun μ => ℓ * (q μ : ℝ)) = fun μ => D.a₀ * ((2 * m * q μ : ℤ) : ℝ) := by
        funext μ; rw [hℓd]; push_cast; ring
      have hw' := hw.shift q
      have := hT 𝓥 δ (fun μ => 2 * m * q μ) h𝓥 hδ
      refine congrArg _ (tendsto_nhds_unique (conv hB' hw') ((conv hB hw).congr' (h𝒰 ?_)))
      filter_upwards [this] with N h
      rw [e]
      refine (h w (lab hw) (inside hℓ.le hs hB hw) ?_).symm
      rw [← e]
      exact inside hℓ.le hs hB' hw'
    · intro μ A hA hA' a b ha hb
      have hr : ∀ {a}, Filled 𝓥 k r δ ℓ δ A a → ∀ {b}, Filled 𝓥 k r δ ℓ δ A b →
          Tendsto (fun N => massWord D i N (reflW D.θ μ a ++ b)) 𝒰 (𝓝 (l (reflW D.θ μ a ++ b))) := by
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
      refine schwarz (v := l (reflW D.θ μ b ++ a)) fun x y => ?_
      have half : ∀ {a}, Filled 𝓥 k r δ ℓ δ A a → (∀ p ∈ a, p.1 ∈ D.G) ∧ Inside tr i δ a ∧
          (∀ p ∈ a, ∀ x ∈ tsupport p.2, δ ≤ x μ) ∧ a.Pairwise (Sep δ) := fun ha =>
        ⟨fun p hp => h𝓥 _ (lab ha p hp), inside hℓ.le hs hA ha, fun p hp x hx => by
          obtain ⟨n, hn, -, hS⟩ := ha.mem hp
          have h1 := (hS hx μ).1
          have h2 : (0 : ℝ) ≤ n μ := by exact_mod_cast hA' n hn
          nlinarith, ha.sep hℓ.le hδ⟩
      have hp := hP μ δ hδ ![a, b] (by
        intro s; fin_cases s
        · exact half ha
        · exact half hb) ![x, y]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hp
      set S := star x * x * l (reflW D.θ μ a ++ a) + star x * y * l (reflW D.θ μ a ++ b) +
        star y * x * l (reflW D.θ μ b ++ a) + star y * y * l (reflW D.θ μ b ++ b) with hS
      have hlim : Tendsto (fun N => star x * x * massWord D i N (reflW D.θ μ a ++ a) +
          star x * y * massWord D i N (reflW D.θ μ a ++ b) +
          (star y * x * massWord D i N (reflW D.θ μ b ++ a) +
          star y * y * massWord D i N (reflW D.θ μ b ++ b))) 𝒰 (𝓝 S) := by
        rw [hS, add_assoc (_ + _)]
        exact (((hr ha ha).const_mul _).add ((hr ha hb).const_mul _)).add
          (((hr hb ha).const_mul _).add ((hr hb hb).const_mul _))
      have hre : ∀ η : ℝ, 0 < η → -η ≤ S.re ∧ |S.im| ≤ η := fun η hη => by
        have hev := h𝒰 (hp η hη)
        refine ⟨ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hlim) ?_,
          le_of_tendsto ((continuous_abs.comp Complex.continuous_im).tendsto _ |>.comp hlim) ?_⟩
        · filter_upwards [hev] with N hN
          obtain ⟨t, ht, hN⟩ := hN
          have := (Complex.abs_re_le_norm _).trans hN
          rw [Complex.sub_re, Complex.ofReal_re, abs_le] at this
          simp only [comp]; linarith [this.1]
        · filter_upwards [hev] with N hN
          obtain ⟨t, ht, hN⟩ := hN
          have := (Complex.abs_im_le_norm _).trans hN
          rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
          exact this
      refine ⟨le_of_forall_pos_le_add fun η hη => by linarith [(hre η hη).1], ?_⟩
      exact abs_nonpos_iff.1 (le_of_forall_pos_le_add fun η hη => by simpa using (hre η hη).2)
    · intro w hw
      exact le_of_tendsto (conv subset_rfl hw).norm (h𝒰 ((hF H hs).mono fun N h => h _ hw))
  have h1 := chess.one_cell hH hw₀
  have h0 : ({0} : Finset (Fin 4 → ℤ)) ⊆ grid H := by
    intro n hn
    rw [Finset.mem_singleton.1 hn]
    refine mem_box.2 fun ν => ?_
    push_cast; simp only [Pi.zero_apply]; omega
  have h2 := (conv h0 (Filled.one hw₀)).norm.eventually (gt_mem_nhds (show ‖l w₀‖ < K + 1 by linarith))
  obtain ⟨N, h3, h4⟩ := (h2.and h𝒰').exists
  exact h4 h3.le

#print axioms MassBridge.ordered_cell

end MassBridge
end
