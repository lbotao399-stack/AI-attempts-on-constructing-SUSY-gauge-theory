import ChargeLimit.Paired
import ChargeLimit.Cells
import ChargeLimit.Gram

/-! Replace an arbitrarily large plateau in a single local vacuum
identity by the finite grid sum. The extra collar is independent of R. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.Physical
open Paired Grid
variable {T : QuantumTheory} {F G : Test → Op T}

theorem OddForm.annulus (hF : OddForm T F) (hG : OddForm T G) (W : Kinematics T)
    {L U r : ℝ} {f g : Test} (hf : Outside L U f) (hg : Within 0 r g)
    (h : U + 2*r < L) : Swap true true (G g) (F f) := by
  induction hG generalizing g with
  | zero => exact Swap.zero _ _ _
  | field l hp =>
    have he := (hF.shell_swap W l hf hg h).symm
    rwa [hp] at he
  | add _ _ ih ik => exact (ih hg).add (ik hg)
  | smul z _ ih => exact (ih hg).smul z
  | conj _ ih => exact ih (fun x hx => hg _ (by rwa [mirror_support] at hx))

namespace Cells
variable (P : Paired T) (W : Kinematics T)

/-- Only one compact cell, in the real part of one vacuum
anticommutator. No word limits or global charge is quantified here. -/
def ZeroCell : Prop :=
  ∀ h : Profile, ∀ᶠ m in atTop,
    (⟪T.vacuum,((P.right (tile h) * P.left (h m) + P.left (h m) * P.right (tile h))
      (vacuum W):T.H)⟫_ℂ).re = 0

/-- A sufficient continuum Ward input, independent of our particular
choice of partition. The target applications only use the special case
of real, odd, compactly smeared currents. -/
def ZeroContact : Prop :=
  ∀ h : Profile, ∀ f : Test, HasCompactSupport (⇑f) → mirror f = f → ∀ᶠ m in atTop,
    ⟪T.vacuum,((P.right f * P.left (h m) + P.left (h m) * P.right f)
      (vacuum W):T.H)⟫_ℂ = 0

theorem ZeroContact.cell (hz : ZeroContact P W) : ZeroCell P W := by
  intro h
  have he : mirror (tile h) = tile h := by ext x; simp
  filter_upwards [hz h _ (tile_compact h) he] with m hm
  rw [hm,Complex.zero_re]

def patch (h : Profile) (N : ℕ) (c : Spatial) : Test :=
  ∑ i ∈ box N, tr (center N i - c) (tile h)

lemma patch_eq (h : Profile) (N : ℕ) (c : Spatial) (x : X) :
    patch h N c x = (↑(h.factors.t (x 3) *
      ∑ i ∈ box N, θ (space x + c - center N i)):ℂ) := by
  simp only [patch,sum_apply,tr_apply,tile_apply,PiLp.sub_apply,point_time,
    sub_zero,map_sub,space_point,sub_sub_eq_add_sub,Finset.mul_sum,Complex.ofReal_sum]

theorem translated_patch (h : Profile) (N : ℕ) (c : Spatial) :
    tr c (patch h N c) = ∑ j ∈ box N, tr (center N j) (tile h) := by
  unfold patch tr
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [SchwartzMap.compSubConstCLM_comp,← point_add,sub_add_cancel]

def row (h g : Profile) (N : ℕ) :=
  ∑ j ∈ box N, ⟪P.Xv W (tile h),P.Xv W (tr (center N j) (tile g))⟫_ℝ

theorem row_patch (h g : Profile) (N : ℕ) :
    row P W h g N = ⟪P.Xv W (tile h),P.Xv W (patch g N 0)⟫_ℝ := by
  simp only [row,patch,sub_zero,map_sum,inner_sum]

/-- The two clocks in the row may be different. This is important for
reducing the continuum input to just one value of the clock. -/
theorem patch_reading (h g : Profile) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ m in atTop, ∀ N : ℕ, ∀ c : Spatial, ‖c‖ + L ≤ (N:ℝ)-1 →
      ⟪P.Xv W (tile h),P.Xv W (patch g N c)⟫_ℝ = ⟪P.Xv W (tile h),P.Xv W (g m)⟫_ℝ := by
  obtain ⟨r,hr,hf⟩ := tile_radius h
  obtain ⟨U,hU,ht⟩ := time_bound g.factors.timeCompact
  let L := U + 2*r + 1
  have hL : U + 2*r < L := by unfold L; linarith
  obtain ⟨δ,hδ,hb⟩ := g.factors.interior
  refine ⟨L,by linarith,?_⟩
  filter_upwards [length_top.eventually (eventually_ge_atTop (L / δ))] with m hm
  intro N c hc
  have hout : Outside L U (patch g N c - g m) := by
    apply outside_of_bounds
    · intro x hx
      have hi : ‖space x+c‖ ≤ (N:ℝ)-1 := by linarith [norm_add_le (space x) c]
      have hj : ‖space x‖ < δ * length m :=
        hx.trans_le ((div_le_iff₀' hδ).mp hm)
      simp [patch_eq,θ_sum _ _ hi,g.factors.eqn,hb _ _ hj]
    · intro x hx
      have hn : g.factors.t (x 3) = 0 := by
        by_contra hn
        exact hx.not_ge (ht _ (subset_tsupport _ hn))
      simp [patch_eq,g.factors.eqn,hn]
  have hop := P.orthogonal W _ _ (P.odd.annulus P.oddStar W hout hf hL)
  rw [map_sub,inner_sub_right,sub_eq_zero] at hop
  exact hop

theorem patch_rows (hz : ZeroCell P W) (h : Profile) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ N : ℕ, ∀ c : Spatial, ‖c‖ + L ≤ (N:ℝ)-1 →
      ⟪P.Xv W (tr c (tile h)), ∑ j ∈ box N, P.Xv W (tr (center N j) (tile h))⟫_ℝ = 0 := by
  obtain ⟨L,hL,hr⟩ := patch_reading P W h h
  obtain ⟨m,hm,he⟩ := (hr.and (hz h)).exists
  refine ⟨L,hL,fun N c hc => ?_⟩
  rw [← map_sum,← translated_patch h N c,P.shift_inner W,hm N c hc,P.anticommutator W,he]

end Cells
end ChargeLimit.Physical
