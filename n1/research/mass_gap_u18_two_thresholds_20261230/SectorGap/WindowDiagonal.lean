import SectorGap.RatioWindows

/-!
# Tracking a coupling by rational windows from the left

The closed right endpoint is included. The diagonal is taken inside
the cutoff sequence already witnessing the three physical limits.
-/

noncomputable section
open Set Filter Topology LatticeGap LatticeDag.Energy
namespace SectorGap.RatioTest
open ZeroGrid FromMoments BareRunning BareRunning.Schedule EnergyGrid

variable {s : Schedule} {L : Listing s.drive} {i : ℕ} {x K γ ε H r e : ℝ}
  {c : ℕ → ℕ}

def Look (L : Listing s.drive) (i : ℕ) (K γ ε : ℝ) : Prop :=
  ∀ a b : ℚ, 0 < (a:ℝ) → (a:ℝ) < (b:ℝ) → (b:ℝ) < s.cost →
    ∀ᶠ N in atTop, ∃ y ∈ Ioo (a:ℝ) (b:ℝ), Station L i N K γ ε y

theorem diagonal (q : Look L i K γ ε) (hx : x ∈ Ioc 0 s.cost) (hc : StrictMono c) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝 x) ∧
      ∀ j, y j ∈ Ioc 0 s.cost ∧ Station L i (c (k j)) K γ ε (y j) := by
  have h (j : ℕ) : ∃ m ≥ j, ∃ y ∈ Ioc 0 s.cost, x - width 0 1 j ≤ y ∧ y ≤ x ∧
      Station L i (c m) K γ ε y := by
    obtain ⟨a,ha,al⟩ := exists_rat_btwn
      (max_lt hx.1 (sub_lt_self x (width_pos zero_lt_one j)))
    obtain ⟨b,ab,bl⟩ := exists_rat_btwn al
    obtain ⟨m,mj,y,yx,t⟩ := ((eventually_ge_atTop j).and
      (hc.tendsto_atTop.eventually (q a b (max_lt_iff.mp ha).1 ab (bl.trans_le hx.2)))).exists
    have r := yx.2.trans bl
    exact ⟨m,mj,y,⟨(max_lt_iff.mp ha).1.trans yx.1,r.le.trans hx.2⟩,
      ((max_lt_iff.mp ha).2.trans yx.1).le,r.le,t⟩
  choose k hk y p a b g using h
  have u : Tendsto (fun j => x - width 0 1 j) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds (x := x) |>.sub (width_zero 0 1)
  exact ⟨k,tendsto_atTop_mono hk tendsto_id,y,
    tendsto_of_tendsto_of_tendsto_of_le_of_le u tendsto_const_nhds a b,
    fun j => ⟨p j,g j⟩⟩

theorem pass (rel : L.Relative) (hx : x ∈ Ioc 0 s.cost) (hc : StrictMono c)
    (h : LimitsAt L.scalar.disk x i c H r e) (margin : H < K)
    (hg : γ < r) (q : Look L i K γ ε) : -e ≤ ε := by
  obtain ⟨k,hk,y,ty,t⟩ := diagonal q hx hc
  have hit := FiniteCell.interior (s := s) hx
  have loc (j : ℕ) := FiniteCell.interior (s := s) (t j).1
  have S := cap L rel
  have R := L.rate_iff.mp s.rate
  have mx := Ioo_subset_Icc_self hit
  obtain ⟨d,hd,D,P,b,u⟩ := extract S R i (c ∘ k)
  have f := u.fixed S R mx
    (show 0 < (b x).re by rw [u.bare_one (unit_rate L i) mx]; exact one_pos)
  have t' : LimitsAt L.scalar.disk x i (c ∘ k) H r e :=
    ⟨h.pos,h.vacuum.comp hk,h.ratio.comp hk,h.energy.comp hk⟩
  obtain ⟨ha,hp,hz⟩ := f.identify hit (EnergyGrid.cut hd t')
  have pos : 0 < (D x).re := ha.symm ▸ Real.exp_pos _
  have eq : (P x).re / (D x).re = r := tendsto_nhds_unique
    ((f.tp.div f.ta pos.ne').congr fun j => (ratio_eq L.scalar.disk mx i _).symm)
    (t'.ratio.comp hd.tendsto_atTop)
  have g := ty.comp hd.tendsto_atTop
  have a₀ := moving u.ta u.da (inside L.scalar.disk mx) g
  have p₀ := moving u.tp u.dp (inside L.scalar.disk mx) g
  have rat := p₀.div a₀ pos.ne'
  have en := u.moving_energy S R (unit_rate L i) mx g (fun j => loc (d j)) pos hp
  rw [eq] at rat
  rw [hz,mul_div_cancel_right₀ _ (mul_pos pos hp).ne'] at en
  have lo : Real.exp (-(vol s.family i*K)) < (D x).re := by
    rw [ha]
    exact Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left margin (vol_pos s.family i)))
  refine le_of_tendsto en.neg ?_
  filter_upwards [a₀.eventually (Ioi_mem_nhds lo),rat.eventually (Ioi_mem_nhds hg)] with j a p
  apply (t (d j)).2
  · rw [← L.ordinary_real (Ioo_subset_Icc_self (loc _))]
    exact le_of_lt a
  rw [Listing.rawRatio,ratio_eq L.scalar.disk (Ioo_subset_Icc_self (loc _))]
  exact le_of_lt p

theorem Windows.sign {extra : ℕ → ℕ → ℝ → ℝ → Prop}
    (q : Windows L extra) (rel : L.Relative) (valid : Valid s extra) :
    Bands.Sign (Reached L) s.cost := by
  intro K ε he
  have big : K < max K 0+1 := by linarith [le_max_left K 0]
  filter_upwards [q (max K 0+1) (by linarith [le_max_right K 0]) ε he] with i t
  rintro x H e ⟨hx,c,hc,r,h⟩ x₀ u
  apply pass rel ⟨hx.1,x₀⟩ hc h (u.trans_lt big) (half_lt_self h.pos)
  intro a b ha ab hb
  filter_upwards [t _ (half_pos h.pos) a b ha ab hb] with N z
  exact station valid he (half_pos h.pos) ha z

theorem Endpoints.sign (q : Endpoints L) (rel : L.Relative) : Bands.Sign (Reached L) s.cost :=
  Windows.sign q rel (fun _ _ _ _ no => no.elim)

theorem Mixed.sign (q : Mixed L) (rel : L.Relative) : Bands.Sign (Reached L) s.cost :=
  Windows.sign q rel (fun _ _ _ _ w => w.bound)

end SectorGap.RatioTest

#print axioms SectorGap.RatioTest.diagonal
#print axioms SectorGap.RatioTest.pass
#print axioms SectorGap.RatioTest.Windows.sign
#print axioms SectorGap.RatioTest.Endpoints.sign
#print axioms SectorGap.RatioTest.Mixed.sign
