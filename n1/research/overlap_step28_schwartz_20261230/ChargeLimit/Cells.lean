import ChargeLimit.Mixed
import ChargeLimit.Profiles
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Compact reference tiles and their local errors. The centre is
translated to the origin *before* any weighted seminorm is estimated. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace ChargeLimit.Physical
namespace Cells

def θ := Grid.tile Real.smoothTransition

lemma θ_bound {x : Spatial} (hx : θ x ≠ 0) : ‖x‖ ≤ 2 :=
  Grid.tile_support (fun _ => Real.smoothTransition.zero_of_nonpos)
    (fun _ => Real.smoothTransition.one_of_one_le) hx

lemma θ_sum (N : ℕ) (x : Spatial) (h : ‖x‖ ≤ (N:ℝ)-1) :
    ∑ i ∈ Grid.box N, θ (x - Grid.center N i) = 1 :=
  Grid.partition (fun _ => Real.smoothTransition.zero_of_nonpos)
    (fun _ => Real.smoothTransition.one_of_one_le) N x h

lemma θ_compact : HasCompactSupport θ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Spatial) 2)
    fun _ hx => by simpa using θ_bound hx

lemma θ_smooth : ContDiff ℝ ∞ θ := by
  unfold θ Grid.tile
  simp only [Fin.prod_univ_three,Grid.window]
  have hχ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  fun_prop

def tile (h : Profile) : Test :=
  test h.factors.t θ h.factors.timeCompact θ_compact h.factors.smoothTime θ_smooth 0

@[simp] lemma tile_apply (h : Profile) (x : X) :
    tile h x = (↑(h.factors.t (x 3) * θ (space x)):ℂ) := by
  change (↑(h.factors.t (x 3) * θ (footprint 0 x)):ℂ) = _
  rw [footprint_zero]

lemma tile_compact (h : Profile) : HasCompactSupport (⇑(tile h)) :=
  compactTest h.factors.timeCompact θ_compact 0

lemma tile_radius (h : Profile) :
    ∃ r : ℝ, 1 ≤ r ∧ Within 0 r (tile h) := by
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport (tile h)) from tile_compact h).exists_bound_of_continuousOn
    (f:=id) continuousOn_id
  exact ⟨max 1 R,le_max_left _ _,fun x hx => by simpa using (hR x hx).trans (le_max_right 1 R)⟩

/-- Change in the profile under a rescaled spatial shift. -/
def diff (h : Profile) (z a : Spatial) := h.factors.b (z-a) - h.factors.b z

/-- Variation of the change across one rescaled cell. -/
def delta (h : Profile) (z : Spatial) (s : ℝ) (a v : Spatial) : ℝ :=
  diff h (z + s • v) a - diff h z a

@[simp] lemma delta_zero_scale (h : Profile) (z a v : Spatial) : delta h z 0 a v = 0 := by
  simp [delta]

@[simp] lemma delta_zero_shift (h : Profile) (z v : Spatial) (s : ℝ) :
    delta h z s 0 v = 0 := by simp [delta,diff]

lemma delta_smooth (h : Profile) :
    ContDiff ℝ ∞ (fun p : ((Spatial × Spatial) × ℝ) × Spatial =>
      delta h p.1.1.1 p.1.2 p.2 p.1.1.2) := by
  have hb := h.factors.smoothSpace
  unfold delta diff
  fun_prop

theorem delta_bound (h : Profile) (B d : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Spatial, ‖z‖ ≤ B → ∀ v : Spatial, ‖v‖ ≤ d →
      ∀ s ∈ Icc (0:ℝ) 1, ∀ a : Spatial, ‖a‖ ≤ 1 →
      |delta h z s a v| ≤ C * s * ‖a‖ := by
  obtain ⟨C,hC,hb⟩ := mixed
    ((isCompact_closedBall (0:Spatial) B).prod (isCompact_closedBall (0:Spatial) d))
    (f:=fun p s a => delta h p.1 s a p.2) (delta_smooth h)
    (fun _ _ => delta_zero_shift ..) (fun _ _ => delta_zero_scale ..)
  refine ⟨C,hC,?_⟩
  intro z hz v hv s hs a ha
  rw [← Real.norm_eq_abs]
  exact hb (z,v) ⟨by simpa using hz,by simpa using hv⟩ s hs a ha

/-- The test left after subtracting the value at the cell centre. -/
def err (h : Profile) (z : Spatial) (s : ℝ) (a : Spatial) : Test :=
  ((tile_compact h).mul_right (f':=fun x : X => (delta h z s a (space x):ℂ))).toSchwartzMap
    (((tile h).smooth ⊤).mul (Complex.ofRealCLM.contDiff.comp
      ((delta_smooth h).comp (((contDiff_const.prodMk space.contDiff).prodMk contDiff_const).prodMk
        contDiff_const))))

@[simp] lemma err_apply (h : Profile) (z : Spatial) (s : ℝ) (a : Spatial) (x : X) :
    err h z s a x = tile h x * (delta h z s a (space x) : ℂ) := rfl

lemma err_support (h : Profile) (z : Spatial) (s : ℝ) (a : Spatial) :
    tsupport (err h z s a) ⊆ tsupport (tile h) := by
  apply closure_mono
  intro x hx he
  exact hx (by rw [err_apply,he,zero_mul])

lemma err_smooth (h : Profile) :
    ContDiff ℝ ∞ (fun p : ((Spatial × ℝ) × Spatial) × X =>
      err h p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  simp only [err_apply]
  apply ContDiff.mul (((tile h).smooth ⊤).comp contDiff_snd)
  apply Complex.ofRealCLM.contDiff.comp
  exact (delta_smooth h).comp
    (((contDiff_fst.fst.fst.prodMk (space.contDiff.comp contDiff_snd)).prodMk
      contDiff_fst.fst.snd).prodMk contDiff_fst.snd)

private lemma rearrange_jets (F : Spatial → ℝ → Spatial → X → ℂ)
    (h : ContDiff ℝ ∞ (fun p : ((Spatial × ℝ) × Spatial) × X =>
      F p.1.1.1 p.1.1.2 p.1.2 p.2)) (j : ℕ) :
    ContDiff ℝ ∞ (fun p : ((Spatial × X) × ℝ) × Spatial =>
      iteratedFDeriv ℝ j (F p.1.1.1 p.1.2 p.2) p.1.1.2) := by
  have hj := smooth_jets (f:=fun y : (Spatial × ℝ) × Spatial => F y.1.1 y.1.2 y.2) h j
  let r (p : ((Spatial × X) × ℝ) × Spatial) : ((Spatial × ℝ) × Spatial) × X :=
    (((p.1.1.1,p.1.2),p.2),p.1.1.2)
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  exact hj.comp hr

lemma err_smooth_jets (h : Profile) (j : ℕ) :
    ContDiff ℝ ∞ (fun p : ((Spatial × X) × ℝ) × Spatial =>
      iteratedFDeriv ℝ j (err h p.1.1.1 p.1.2 p.2) p.1.1.2) :=
  rearrange_jets (fun z s a => ⇑(err h z s a)) (err_smooth h) j

lemma err_zero_shift (h : Profile) (z : Spatial) (s : ℝ) : ⇑(err h z s 0) = fun _ => 0 := by
  ext x
  simp only [err_apply,delta_zero_shift,Complex.ofReal_zero,mul_zero]

lemma err_zero_scale (h : Profile) (z a : Spatial) : ⇑(err h z 0 a) = fun _ => 0 := by
  ext x
  simp only [err_apply,delta_zero_scale,Complex.ofReal_zero,mul_zero]

theorem err_jet (h : Profile) (B : ℝ) (i j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Spatial, ‖z‖ ≤ B → ∀ s ∈ Icc (0:ℝ) 1,
      ∀ a : Spatial, ‖a‖ ≤ 1 → jet i j (err h z s a) ≤ C * s * ‖a‖ := by
  obtain ⟨r,hr,hsupp⟩ := tile_radius h
  have hr' : 0 ≤ r := zero_le_one.trans hr
  obtain ⟨C,hC,hb⟩ := mixed
    ((isCompact_closedBall (0:Spatial) B).prod (isCompact_closedBall (0:X) r))
    (f:=fun p s a => iteratedFDeriv ℝ j (err h p.1 s a) p.2)
    (err_smooth_jets h j) (by intros; simp [err_zero_shift]) (by intros; simp [err_zero_scale])
  refine ⟨r^i * C,by positivity,?_⟩
  intro z hz s hs a ha
  have hs' := hs.1
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  by_cases hx : x ∈ tsupport (tile h)
  · have hx' : ‖x‖ ≤ r := by simpa using hsupp x hx
    have hd := hb (z,x) ⟨by simpa using hz,by simpa using hx'⟩ s hs a ha
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx' _) hd (norm_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  · have he : iteratedFDeriv ℝ j (err h z s a) x = 0 := by
      by_contra hn
      exact hx (err_support h z s a (support_iteratedFDeriv_subset j hn))
    rw [he,norm_zero,mul_zero]
    positivity

theorem err_cost (h : Profile) (B : ℝ) (t : Finset (ℕ × ℕ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Spatial, ‖z‖ ≤ B → ∀ s ∈ Icc (0:ℝ) 1,
      ∀ a : Spatial, ‖a‖ ≤ 1 → cost t (err h z s a) ≤ C * s * ‖a‖ := by
  choose C hC hb using fun ij : ℕ × ℕ => err_jet h B ij.1 ij.2
  refine ⟨∑ ij ∈ t, C ij,Finset.sum_nonneg fun ij _ => hC ij,?_⟩
  intro z hz s hs a ha
  rw [Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun ij _ => hb ij z hz s hs a ha

end Cells
end ChargeLimit.Physical
