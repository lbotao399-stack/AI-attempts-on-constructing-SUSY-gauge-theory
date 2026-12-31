import ChargeLimit.Cancellation

/-! A single reference clock suffices. On a finite, centrally symmetric
grid the two slots of the real pairing may be exchanged. Conservation
changes the clock on the plateau side, so it changes the local slot too. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.Physical.Cells
open Paired Grid
variable {T : QuantumTheory} {z y : ℂ}

def flip (N : ℕ) (i : Index) : Index := fun k => 2*N-i k

lemma flip_mem {N : ℕ} {i : Index} (_ : i ∈ box N) : flip N i ∈ box N := by
  apply Fintype.mem_piFinset.mpr
  intro k
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))

lemma flip_twice {N : ℕ} {i : Index} (hi : i ∈ box N) : flip N (flip N i) = i := by
  ext k
  exact Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp hi k)))

lemma center_flip {N : ℕ} {i : Index} (hi : i ∈ box N) :
    center N (flip N i) = -center N i := by
  ext k
  have hk : i k ≤ 2*N := Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp hi k))
  simp only [center,flip,Nat.cast_sub hk,Pi.neg_apply]
  push_cast
  ring

lemma point_neg (a : Spatial) : point (-a) = -point a := by
  have he := point_add (-a) a
  rw [neg_add_cancel,point_zero] at he
  exact neg_eq_of_add_eq_zero_left he.symm |>.symm

lemma tr_inv (a : Spatial) (f : Test) : tr a (tr (-a) f) = f := by
  ext x
  simp [point_neg]

theorem row_symm (P : Paired T) (W : Kinematics T) (h g : Profile) (N : ℕ) :
    row P W h g N = row P W g h N := by
  unfold row
  apply Finset.sum_bij' (fun i _ => flip N i) (fun i _ => flip N i)
    (fun _ hi => flip_mem hi) (fun _ hi => flip_mem hi)
    (fun _ hi => flip_twice hi) (fun _ hi => flip_twice hi)
  intro i hi
  rw [center_flip hi,← P.shift_inner W (center N i) (tile g),tr_inv,real_inner_comm]

lemma row_eventual (P : Paired T) (W : Kinematics T) (h g : Profile) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ m in atTop,
      row P W h g N = ⟪P.Xv W (tile h),P.Xv W (g m)⟫_ℝ := by
  obtain ⟨L,_,hL⟩ := patch_reading P W h g
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (L+1))] with N hN
  filter_upwards [hL] with m hm
  rw [row_patch,hm N 0 (by rw [norm_zero]; linarith)]

lemma read_sub (P : Paired T) (V : Kinematics T) (k f g : Test)
    (h : Swap true true (P.right k) (P.left (f-g))) :
    ⟪P.Xv V k,P.Xv V f⟫_ℝ = ⟪P.Xv V k,P.Xv V g⟫_ℝ := by
  have e := P.orthogonal V k (f-g) h
  rw [map_sub,inner_sub_right] at e
  exact sub_eq_zero.mp e

variable (W : Kinematics T) (c : conserved T z y) (α : Fin 2)
include c

lemma change_clock (h f g : Profile) :
    ∀ᶠ m in atTop,
      ⟪(currents W z y α).Xv W (tile h),(currents W z y α).Xv W (f m)⟫_ℝ =
      ⟪(currents W z y α).Xv W (tile h),(currents W z y α).Xv W (g m)⟫_ℝ := by
  let P := currents W z y α
  obtain ⟨r,hr,hh⟩ := tile_radius h
  obtain ⟨U,δ,_,hδ,hs⟩ := shell_decomposition f g
  filter_upwards [length_top.eventually (eventually_gt_atTop ((U+2*r)/δ))] with m hm
  obtain ⟨F,hF⟩ := hs m m
  have hgap : U+2*r < δ * min (length m) (length m) := by
    rw [min_self]
    exact (div_lt_iff₀' hδ).mp hm
  have hop : Swap true true (P.right (tile h)) (P.left (f m - g m)) := by
    rw [P.odd.sub W]
    change Swap true true _ ((direct c α).J f m - (direct c α).J g m)
    rw [(direct c α).diff_shell W f g m m F]
    apply Swap.symm
    exact Swap.sum _ fun μ _ =>
      (((direct c α).odd μ).annulus P.oddStar W (hF μ) hh hgap).symm
  exact read_sub P W (tile h) (f m) (g m) hop

theorem row_eq (h f g : Profile) :
    ∀ᶠ N in atTop, row (currents W z y α) W h f N = row (currents W z y α) W h g N := by
  filter_upwards [row_eventual (currents W z y α) W h f,
    row_eventual (currents W z y α) W h g] with N h₁ h₂
  obtain ⟨m,hm,hm',he⟩ := (h₁.and (h₂.and (change_clock W c α h f g))).exists
  exact hm.trans (he.trans hm'.symm)

theorem clocks (h g : Profile) :
    ∀ᶠ m in atTop,
      ⟪(currents W z y α).Xv W (tile h),(currents W z y α).Xv W (h m)⟫_ℝ =
      ⟪(currents W z y α).Xv W (tile g),(currents W z y α).Xv W (g m)⟫_ℝ := by
  let P := currents W z y α
  obtain ⟨N,h₁,h₂,h₃,h₄⟩ := ((row_eventual P W h h).and
    ((row_eventual P W g g).and ((row_eq W c α h h g).and (row_eq W c α g h g)))).exists
  filter_upwards [h₁,h₂] with m hm hn
  exact hm.symm.trans (h₃.trans ((row_symm P W h g N).trans (h₄.trans hn)))

end ChargeLimit.Physical.Cells
