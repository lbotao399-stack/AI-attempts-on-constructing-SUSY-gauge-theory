import XuGap.LorentzDomain
import XuGap.ChargeSpectrum

/-!
# Spectral cutoffs on the common domain

The high-energy inequality and the endpoint convention of the
superalgebra argument follow from the same spectral measure.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem BoundedSymbol.diff {f g : FourMomentum → ℂ}
    (h : BoundedSymbol f) (k : BoundedSymbol g) :
    BoundedSymbol (fun p => f p - g p) := by
  obtain ⟨a,ha⟩ := h.2
  obtain ⟨b,hb⟩ := k.2
  exact ⟨h.1.sub k.1,a+b,fun p => (norm_sub_le _ _).trans (add_le_add (ha p) (hb p))⟩

theorem BoundedSymbol.product {f g : FourMomentum → ℂ}
    (h : BoundedSymbol f) (k : BoundedSymbol g) :
    BoundedSymbol (fun p => f p * g p) := by
  obtain ⟨a,ha⟩ := h.2
  obtain ⟨b,hb⟩ := k.2
  refine ⟨h.1.mul k.1,a*b,fun p => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (ha p) (hb p) (norm_nonneg _) ((norm_nonneg _).trans (ha p))

theorem firstMoment_bounded (e : ℝ) :
    BoundedSymbol (fun p => (firstMoment e p : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp (firstMoment_measurable e),max e 0,?_⟩
  intro p
  rw [Complex.norm_real,Real.norm_of_nonneg (firstMoment_nonneg _ _)]
  exact firstMoment_le _ _

variable (S : JointSpectrum H)

theorem JointSpectrum.cut_smooth (e : ℝ) (x : H) :
    S.cut e x ∈ S.resolution.smooth := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 e)
  have hne := (le_max_right 0 e).trans hn.le
  have hn0 : 0 < n := by exact_mod_cast (le_max_left 0 e).trans_lt hn
  have hc := S.nested hne
  have he : S.cut n * S.cut e = S.cut e := by
    unfold JointSpectrum.cut
    rw [← S.mul (energySymbol_bounded _) (energySymbol_bounded _)]
    rw [show (fun p => energySymbol n p * energySymbol e p) =
      (fun p => energySymbol e p * energySymbol n p) from funext fun _ => mul_comm _ _,
      S.mul (energySymbol_bounded _) (energySymbol_bounded _)]
    exact hc
  have h := S.resolution.slice_smooth n (S.cut e x)
  rwa [← S.intervals n hn0, ← ContinuousLinearMap.mul_apply,he] at h

theorem JointSpectrum.cut_right (e : ℝ) (x : H) (h : ∀ f, e < f → S.cut f x = x) :
    S.cut e x = x := by
  let r (n : ℕ) : ℝ := e + 1/((n:ℝ)+1)
  have hr (n : ℕ) : e < r n := lt_add_of_pos_right _ (by positivity)
  have ht : Tendsto r atTop (𝓝 e) := by
    simpa [r] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add e
  have hp (p : FourMomentum) : Tendsto (fun n => energySymbol (r n) p) atTop
      (𝓝 (energySymbol e p)) := by
    refine tendsto_const_nhds.congr' ?_
    rcases le_or_gt p.1 e with hle | hgt
    · exact Eventually.of_forall fun n => by simp [energySymbol,hle,hle.trans (hr n).le]
    · filter_upwards [ht.eventually (gt_mem_nhds hgt)] with n hn
      simp [energySymbol,not_le.mpr hgt,not_le.mpr hn]
  have hb (n : ℕ) (p : FourMomentum) :
      ‖energySymbol (r n) p - energySymbol e p‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans ((add_le_add (energySymbol_unit _ _)
      (energySymbol_unit _ _)).trans (by norm_num))
  have hl := S.strong _ _ (fun _ => energySymbol_bounded _) (energySymbol_bounded e) hb hp x
  exact tendsto_nhds_unique hl
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (h (r n) (hr n)).symm))

theorem JointSpectrum.HP_bound {e : ℝ} (he : 0 ≤ e) : ‖S.HP e‖ ≤ e := by
  apply S.cost (firstMoment_bounded e)
  intro p
  rw [Complex.norm_real,Real.norm_of_nonneg (firstMoment_nonneg _ _)]
  exact (firstMoment_le _ _).trans (max_eq_left he).le

theorem JointSpectrum.cut_HP (e f : ℝ) : S.cut e * S.HP f = S.HP (min e f) := by
  unfold JointSpectrum.cut JointSpectrum.HP
  rw [← S.mul (energySymbol_bounded _) (firstMoment_bounded _)]
  congr 1
  funext p
  by_cases ha : p.1 ≤ e <;> by_cases hb : p.1 ≤ f <;>
    simp [energySymbol,firstMoment,le_min_iff,ha,hb]

theorem JointSpectrum.tail {e f : ℝ} (he : 0 ≤ e) (hef : e ≤ f) (x : H) :
    e * ‖S.cut f x - S.cut e x‖ ≤ ‖S.HP f x - S.HP e x‖ := by
  let a := fun p => energySymbol f p - energySymbol e p
  let b := fun p => (firstMoment f p : ℂ) - (firstMoment e p : ℂ)
  have ha : BoundedSymbol a := (energySymbol_bounded f).diff (energySymbol_bounded e)
  have hb : BoundedSymbol b := (firstMoment_bounded f).diff (firstMoment_bounded e)
  have hx : S.cut f x - S.cut e x = S.read a x :=
    (congrArg (fun A : H →L[ℂ] H => A x)
      (S.sub (energySymbol_bounded f) (energySymbol_bounded e))).symm
  have hy : S.HP f x - S.HP e x = S.read b x :=
    (congrArg (fun A : H →L[ℂ] H => A x)
      (S.sub (firstMoment_bounded f) (firstMoment_bounded e))).symm
  have hi (p : FourMomentum) : e * ‖a p‖ ≤ ‖b p‖ := by
    by_cases hp : p.1 ≤ e
    · simp [a,b,energySymbol,firstMoment,hp,hp.trans hef]
    by_cases hq : p.1 ≤ f
    · have h := le_of_not_ge hp
      simpa [a,b,energySymbol,firstMoment,hp,hq,max_eq_left (he.trans h),
        Real.norm_of_nonneg (he.trans h)] using h
    · simp [a,b,energySymbol,firstMoment,hp,hq]
  letI := S.finite x
  have aux (v : FourMomentum → ℂ) (hv : BoundedSymbol v) :
      Integrable (fun p => ‖v p‖^2) (S.μ x) := by
    obtain ⟨c,hc⟩ := hv.2
    refine (integrable_const (c^2)).mono' (hv.1.norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hc p) _
  rw [hx,hy]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,S.square ha,S.square hb,← integral_const_mul]
  apply integral_mono ((aux a ha).const_mul _) (aux b hb)
  intro p
  change e^2 * ‖a p‖^2 ≤ ‖b p‖^2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hi p) _

theorem JointSpectrum.reduce (G : Module.End ℂ S.resolution.smooth)
    (h : ∀ e, 0 ≤ e → ∀ x : S.resolution.smooth, S.cut e (G x) = S.HP e x)
    (e : ℝ) (he : 0 ≤ e) (x : S.resolution.smooth) :
    S.cut e (G x) = (G ⟨S.cut e x,S.cut_smooth _ _⟩ : H) := by
    have hl := S.cut_tendsto (G ⟨S.cut e x,S.cut_smooth _ _⟩)
    apply tendsto_nhds_unique _ hl
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop e)] with n hn
    rw [h _ (Nat.cast_nonneg n),h e he]
    change S.HP e x = S.HP n (S.cut e x)
    have hk : S.HP n * S.cut e = S.cut e * S.HP n := by
      unfold JointSpectrum.cut JointSpectrum.HP
      rw [← S.mul (firstMoment_bounded _) (energySymbol_bounded _),
        ← S.mul (energySymbol_bounded _) (firstMoment_bounded _)]
      exact congrArg S.read (funext fun _ => mul_comm _ _)
    rw [← ContinuousLinearMap.mul_apply,hk,S.cut_HP,min_eq_left hn]

/-- Identification of the generator by its cutoffs is enough for the
full energy-cut interface used by the superalgebra. -/
theorem JointSpectrum.energyCut (G : Module.End ℂ S.resolution.smooth)
    (h : ∀ e, 0 ≤ e → ∀ x : S.resolution.smooth, S.cut e (G x) = S.HP e x) :
    EnergyCut G S.cut where
  domain e _ := S.cut_smooth e
  contract e _ := (S.cut_band e).contraction
  hermitian e _ := (S.cut_band e).hermitian
  idem e _ := (S.cut_band e).idem
  reduce := S.reduce G h
  low e he x hx := by
    have hi : S.cut e (G x) = (G x : H) := by
      rw [S.reduce G h e he, show (⟨S.cut e x,S.cut_smooth _ _⟩ : S.resolution.smooth) =
        x from Subtype.ext hx]
    change ‖(G x : H)‖ ≤ _
    rw [← hi,h e he]
    exact (S.HP e).le_of_opNorm_le (S.HP_bound he) _
  high e he x := by
    apply le_of_tendsto_of_tendsto
      (((S.cut_tendsto x).sub_const (S.cut e x)).norm.const_mul e)
      (((S.cut_tendsto (G x)).sub_const (S.cut e (G x))).norm)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop e)] with n hn
    rw [h _ (Nat.cast_nonneg n),h e he]
    exact S.tail he hn x
  right e _ := S.cut_right e

#print axioms XuGap.BoundedSymbol.diff
#print axioms XuGap.BoundedSymbol.product
#print axioms XuGap.firstMoment_bounded
#print axioms XuGap.JointSpectrum.cut_smooth
#print axioms XuGap.JointSpectrum.cut_right
#print axioms XuGap.JointSpectrum.HP_bound
#print axioms XuGap.JointSpectrum.cut_HP
#print axioms XuGap.JointSpectrum.tail
#print axioms XuGap.JointSpectrum.reduce
#print axioms XuGap.JointSpectrum.energyCut

end XuGap
