import XuGap.OriginalU11JointApprox851

/-! Extend an actual word map by the exact graph seminorm estimates.
No global supercharge map on the physical smooth space is assumed. -/
noncomputable section
open Filter Topology
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S:JointSpectrum H)
local notation "D" => S.resolution.smooth
variable {W:Submodule ℂ D}

def OriginalU11WordMapRegular851 (W : Submodule ℂ D) (T : W →ₗ[ℂ] D) : Prop :=
  ∀ (m : ℕ), ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (w : W),
    S.resolution.pieces.p m (T w) ≤ C * S.resolution.pieces.p k (w.val)

omit [CompleteSpace H] in
theorem originalU11WordMap_diff851 (W : Submodule ℂ S.resolution.smooth) (T : W →ₗ[ℂ] S.resolution.smooth) {m k:ℕ} {C:ℝ}
    (hC:0≤C) (hb:∀ w:W,S.resolution.pieces.p m (T w)≤C*S.resolution.pieces.p k w.val)
    (u v:W) (x:D):S.resolution.pieces.p m (T u-T v)≤C*(S.resolution.pieces.p k (u.val-x)+S.resolution.pieces.p k (v.val-x)):=by
  rw [←map_sub]
  refine (hb (u-v)).trans (mul_le_mul_of_nonneg_left ?_ hC)
  change S.resolution.pieces.p k (u.val-v.val)≤_
  rw [show u.val-v.val=(u.val-x)+(-(v.val-x)) by abel]
  exact (map_add_le_add _ _ _).trans_eq (by rw [map_neg_eq_map])

omit [CompleteSpace H] in
theorem originalU11WordMap_Hdiff851 (W : Submodule ℂ D) (T : W →ₗ[ℂ] D) (hT:OriginalU11WordMapRegular851 S W T)
    {u v:ℕ→W} {x:D} (hu:OriginalU11WordApprox851 S u x)
    (hv:OriginalU11WordApprox851 S v x):
    Tendsto (fun n=>‖(T (u n):H)-(T (v n):H)‖) atTop (𝓝 0):=by
  obtain ⟨k,C,hC,hb⟩:=hT 2
  refine squeeze_zero (g:=fun n=>2*C*(S.resolution.pieces.p k ((u n).val-x)+S.resolution.pieces.p k ((v n).val-x)))
    (fun _=>norm_nonneg _) (fun n=>?_) ?_
  · rw [←Submodule.coe_sub]
    calc
      _≤2*S.resolution.pieces.p 2 (T (u n)-T (v n)):=S.resolution.norm_bound _
      _≤_ :=by
        change _≤2*C*(S.resolution.pieces.p k ((u n).val-x)+S.resolution.pieces.p k ((v n).val-x))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (originalU11WordMap_diff851 S W T hC hb _ _ x) (by norm_num)
  simpa using ((hu k).add (hv k)).const_mul (2*C)

omit [CompleteSpace H] in
theorem originalU11WordMap_cauchy851 (W : Submodule ℂ D) (T : W →ₗ[ℂ] D) (hT:OriginalU11WordMapRegular851 S W T)
    {u:ℕ→W} {x:D} (hu:OriginalU11WordApprox851 S u x):
    CauchySeq (fun n=>(T (u n):H)):=by
  obtain ⟨k,C,hC,hb⟩:=hT 2
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have ht:Tendsto (fun n=>2*C*S.resolution.pieces.p k ((u n).val-x)) atTop (𝓝 0):=by
    simpa using (hu k).const_mul (2*C)
  obtain ⟨N,hN⟩:=eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N,fun m hm n hn=>?_⟩
  rw [dist_eq_norm,←Submodule.coe_sub]
  calc
    _≤2*S.resolution.pieces.p 2 (T (u m)-T (u n)):=S.resolution.norm_bound _
    _≤2*(C*(S.resolution.pieces.p k ((u m).val-x)+S.resolution.pieces.p k ((u n).val-x))):=
      mul_le_mul_of_nonneg_left (originalU11WordMap_diff851 S W T hC hb _ _ x) (by norm_num)
    _=2*C*S.resolution.pieces.p k ((u m).val-x)+2*C*S.resolution.pieces.p k ((u n).val-x):=by ring
    _<ε:=by linarith [hN m hm,hN n hn]

theorem originalU11WordMap_limit851 (W : Submodule ℂ D) (T : W →ₗ[ℂ] D) (hT : OriginalU11WordMapRegular851 S W T) {u : ℕ → W} {x : D}
    (hu:OriginalU11WordApprox851 S u x):
    ∃ (y : D), Tendsto (fun n : ℕ => (T (u n) : H)) atTop (𝓝 (y:H)) ∧
      ∀ m k:ℕ,∀ C:ℝ,0≤C→(∀ w:W,S.resolution.pieces.p m (T w)≤C*S.resolution.pieces.p k w.val)→S.resolution.pieces.p m y≤C*S.resolution.pieces.p k x:=by
  obtain ⟨y,hy⟩:=cauchySeq_tendsto_of_complete (originalU11WordMap_cauchy851 S W T hT hu)
  have hbnd (m k:ℕ) (C:ℝ) (hC:0≤C) (hb:∀ w:W,S.resolution.pieces.p m (T w)≤C*S.resolution.pieces.p k w.val) (j:ℕ):
      (1+(j:ℝ))^m*‖S.resolution.band j y‖≤C*S.resolution.pieces.p k x:=by
    have hl:=(((S.resolution.band j).continuous.continuousAt.tendsto.comp hy).norm).const_mul ((1+(j:ℝ))^m)
    have hr:Tendsto (fun n=>C*(S.resolution.pieces.p k x+S.resolution.pieces.p k ((u n).val-x))) atTop (𝓝 (C*S.resolution.pieces.p k x)):=by
      simpa using ((hu k).const_add (S.resolution.pieces.p k x)).const_mul C
    apply le_of_tendsto_of_tendsto hl hr
    refine Eventually.of_forall fun n=>?_
    have h0:=S.resolution.pieces.dom m j (T (u n))
    change (1+(j:ℝ))^m*‖S.resolution.band j (T (u n):H)‖≤_ at h0
    refine h0.trans ((hb (u n)).trans (mul_le_mul_of_nonneg_left ?_ hC))
    calc
      S.resolution.pieces.p k (u n).val = S.resolution.pieces.p k (x+((u n).val-x)) := by congr 1; abel
      _ ≤ _ := map_add_le_add (S.resolution.pieces.p k) x ((u n).val-x)
  have hyD:y∈D:=by
    intro m
    obtain ⟨k,C,hC,hb⟩:=hT m
    exact ⟨C*S.resolution.pieces.p k x,hbnd m k C hC hb⟩
  refine ⟨⟨y,hyD⟩,hy,fun m k C hC hb=>?_⟩
  apply S.resolution.pieces.least
  exact hbnd m k C hC hb

#print axioms XuGap.NativeSchwartz.originalU11WordMap_diff851
#print axioms XuGap.NativeSchwartz.originalU11WordMap_Hdiff851
#print axioms XuGap.NativeSchwartz.originalU11WordMap_cauchy851
#print axioms XuGap.NativeSchwartz.originalU11WordMap_limit851
end XuGap.NativeSchwartz
