import SelectedSector.Wall

/-! A countable family of real probes suffices for all complex
compact tests. Point continuity is used only after the wall is fixed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} (F : ContinuumFields S.resolution ι)

theorem center_limit (i : ι) (u v : S.resolution.smooth) (x : Momentum) :
    Tendsto (fun k => ⟪(u:H),((F.smear i (center x k).val).act v:H)⟫_ℂ)
      atTop (𝓝 ((F.form i).read x u v)) := by
  have h := shortBump_average zero_lt_one
    (((F.form i).continuous u v).comp (continuous_id.add (continuous_const (y:=x))))
  simp only [Function.comp_def,id_eq,zero_add] at h
  refine h.congr' ?_
  filter_upwards with k
  rw [F.sample _ _ (center x k).property.1]
  conv_rhs => rw [←integral_add_right_eq_self _ x]
  apply integral_congr_ae
  filter_upwards with y
  change _ = actualTestShift x (spacetimeBump _) (y+x) * _
  rw [actualTestShift_apply,add_sub_cancel_right,←Complex.coe_smul,smul_eq_mul]
  rfl

theorem dense_on {q : ℕ → Momentum} (hq : DenseRange q) {U : Set Momentum} (hU : IsOpen U)
    {f g : Momentum → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ k, q k ∈ U → f (q k) = g (q k)) :
    EqOn f g U := by
  intro x hx
  by_contra ne
  have hc : IsOpen (U ∩ {x | f x ≠ g x}) := hU.inter (isOpen_ne_fun hf hg)
  obtain ⟨k,hk,he⟩ := hq.exists_mem_open hc ⟨x,hx,ne⟩
  exact he (h k hk)

variable {D E : Module.End ℂ S.resolution.smooth} (e : CoreAdjoint D E)

omit [CompleteSpace H] in
theorem adjoint_swap (e : CoreAdjoint D E) (u v : S.resolution.smooth) :
    ⟪(E u:H),(v:H)⟫_ℂ = ⟪(u:H),(D v:H)⟫_ℂ := by
  change ⟪E u,v⟫_ℂ = ⟪u,D v⟫_ℂ
  rw [←inner_conj_symm,←e,inner_conj_symm]

omit [CompleteSpace H] in
theorem probe_zero {A : Module.End ℂ S.resolution.smooth} :
    probeWord A D = 0 ↔ D*A = A*D := by
  rw [probeWord_apply,smul_eq_zero,or_iff_right Complex.I_ne_zero,sub_eq_zero]

include e in
theorem extend_probe (i : ι) {n : ℕ} {q : ℕ → Momentum} (hq : DenseRange q)
    (h : ∀ m, q m ∈ interiorCone n → ∀ᶠ k in atTop,
      probeWord (F.smear i (center (q m) k).val).act D = 0)
    (f : SpaceTest) (hf : HasCompactSupport (⇑f : Momentum → ℂ))
    (hs : tsupport f ⊆ interiorCone n) :
    probeWord (F.smear i f).act D = 0 := by
  apply probe_zero.mpr
  apply core_operator_ext
  intro u v
  have a : EqOn (fun x => (F.form i).read x (E u) v)
      (fun x => (F.form i).read x u (D v)) (interiorCone n) := by
    apply dense_on hq (open_cone n) ((F.form i).continuous _ _) ((F.form i).continuous _ _)
    intro m hm
    apply tendsto_nhds_unique ((center_limit F i (E u) v (q m)).congr' _)
      (center_limit F i u (D v) (q m))
    filter_upwards [h m hm] with k hk
    rw [adjoint_swap e,←Module.End.mul_apply,probe_zero.mp hk,Module.End.mul_apply]
  rw [Module.End.mul_apply,Module.End.mul_apply,←adjoint_swap e,F.sample _ f hf,F.sample _ f hf]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : f x = 0
  · rw [hx,zero_mul,zero_mul]
  · exact congrArg (f x * ·) (a (hs (subset_tsupport _ hx)))

#print axioms XuGap.SelectedSector.center_limit
#print axioms XuGap.SelectedSector.dense_on
#print axioms XuGap.SelectedSector.adjoint_swap
#print axioms XuGap.SelectedSector.probe_zero
#print axioms XuGap.SelectedSector.extend_probe
end XuGap.SelectedSector
