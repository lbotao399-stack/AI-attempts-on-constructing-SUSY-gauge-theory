import XuGap.CutResolvent
import XuGap.ResolventStep

/-!
# Approximate solution in an arbitrarily high energy norm, Xu D.2
-/
noncomputable section
open Filter Topology
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {N T : Module.End ℂ D}

def Approximates (N T : Module.End ℂ D) (m : ℕ) (t : ℝ) : Prop :=
  ∀ y : D, ∃ u : ℕ → D,
    Tendsto (fun j => ep N m (shifted T t (u j) - y)) atTop (𝓝 0)

theorem RegularCuts.approximates [CompleteSpace H] (p : RegularCuts N)
    (a : TimeRegular N T) (ht : T.IsSymmetric) (m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → Approximates N T m t := by
  obtain ⟨δ,hd,he⟩ := p.small_inverse a ht (m+2)
  obtain ⟨C,hc,ec⟩ := p.truncation a m
  refine ⟨δ,hd,fun t hs y => ?_⟩
  choose u hu using fun j => p.solve ht a j t y
  let b := |t| * (C * (2 * ep N (m+2) y))
  have hlim : Tendsto (fun j : ℕ => b / (1+(j:ℝ))) atTop (𝓝 0) :=
    by simpa only [add_comm (1 : ℝ),← mul_div_assoc,mul_one,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul b)
  refine ⟨u,squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hlim⟩
  have hi := he t hs j (u j)
  rw [hu] at hi
  rw [le_div_iff₀' (by positivity : 0 < 1+(j:ℝ)),← hu j,shift_difference,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((ec _ _).trans (mul_le_mul_of_nonneg_left hi hc)) (abs_nonneg _)

theorem Approximates.dense (hd : Dense (D : Set H)) (hn : ∀ x, ‖x‖ ≤ ‖N x‖)
    {m : ℕ} {t : ℝ} (ap : Approximates N T m t) : DenseRange (shiftMap T t) := by
  have hsub : (D : Set H) ⊆ closure (Set.range (shiftMap T t)) := by
    intro y hy
    obtain ⟨u,hu⟩ := ap ⟨y,hy⟩
    have he : Tendsto (fun j => shiftMap T t (u j)) atTop (𝓝 y) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun j => ep_includes hn m (shifted T t (u j) - ⟨y,hy⟩)) hu
    exact mem_closure_of_tendsto he (Eventually.of_forall fun j => ⟨u j,rfl⟩)
  exact fun x => closure_minimal hsub isClosed_closure (hd x)

def CoreField.Polynomial (F : CoreField D) (N : Module.End ℂ D) : Prop :=
  ∃ (m : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ x, ‖F.act x‖ ≤ c * ep N m x

theorem CoreResolvent.stable_of_approx (d : Dense (D : Set H)) (hn : ∀ x, ‖x‖ ≤ ‖N x‖)
    {t : ℝ} {R : H →L[ℂ] H} (h : CoreResolvent T t R)
    (F : CoreField D) (hc : Commute T F.act) {m : ℕ} {c : ℝ}
    (hb : ∀ x, ‖F.act x‖ ≤ c * ep N m x) (ap : Approximates N T m t) :
    (F.closure d).Stable R R := by
  apply F.stable_of_rel d
  intro y
  obtain ⟨u,hu⟩ := ap y
  have hv : Tendsto (fun j => shiftMap T t (u j)) atTop (𝓝 (y : H)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun j => ep_includes hn m (shifted T t (u j) - y)) hu
  have hw : Tendsto (fun j => shiftMap T t (F.act (u j))) atTop (𝓝 (F.act y : H)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hcu := hu.const_mul c
    rw [mul_zero] at hcu
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hcu
    have he : shifted T t (F.act (u j)) = F.act (shifted T t (u j)) := by
      rw [shifted_apply,shifted_apply,map_add,map_smul,← Module.End.mul_apply,hc.eq]
      rfl
    change ‖shifted T t (F.act (u j)) - F.act y‖ ≤ _
    rw [he,← map_sub]
    exact hb _
  apply (F.closure d).limit_pair ((R.continuous.tendsto _).comp hv)
    ((R.continuous.tendsto _).comp hw)
  intro j
  simp only [Function.comp_apply,h.left]
  exact F.closure_act d _

#print axioms XuGap.RegularCuts.approximates
#print axioms XuGap.Approximates.dense
#print axioms XuGap.CoreResolvent.stable_of_approx

end XuGap
