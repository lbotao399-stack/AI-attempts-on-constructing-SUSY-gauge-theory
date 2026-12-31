import ChargeLimit.ChamberDense

/-! On a fixed compact set in a strict chamber a pointwise bound on
all tests implies one finite-seminorm bound. The proof also works
for a lower semicontinuous L¹ cost. -/
noncomputable section
open Paper Filter Set Topology
open scoped SchwartzMap
namespace ChargeLimit.Ordered
variable {k n : ℕ}

abbrev Jets := Finset (ℕ × ℕ)

def jetSum (J : Jets) (f : 𝓢(Points k,ℂ)) : ℝ :=
  ∑ i ∈ J, SchwartzMap.seminorm ℂ i.1 i.2 f

lemma jetSum_nonneg (J : Jets) (f : 𝓢(Points k,ℂ)) : 0 ≤ jetSum J f :=
  Finset.sum_nonneg fun _ _ => apply_nonneg _ _

lemma jetSum_continuous (J : Jets) : Continuous (jetSum (k:=k) J) := by
  unfold jetSum
  exact continuous_finsetSum _ (fun i _ => (schwartz_withSeminorms ℂ (Points k) ℂ).continuous_seminorm i)

lemma jetSum_pos {J : Jets} (hj : (0,0) ∈ J) {f : 𝓢(Points k,ℂ)} (hf : f ≠ 0) :
    0 < jetSum J f := by
  by_contra! h
  have hz : SchwartzMap.seminorm ℂ 0 0 f ≤ 0 :=
    (Finset.single_le_sum (f:=fun i : ℕ × ℕ => SchwartzMap.seminorm ℂ i.1 i.2 f)
      (fun _ _ => apply_nonneg _ _) hj).trans h
  apply hf
  ext x
  simpa using (f.le_seminorm ℂ 0 0 x).trans hz

lemma open_disk {U : Set (localTests k n)} (h : U ∈ 𝓝 (0:localTests k n)) :
    ∃ J : Jets, (0,0) ∈ J ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ f : localTests k n, jetSum J f.val < ε → f ∈ U := by
  rw [nhds_subtype_eq_comap] at h
  obtain ⟨V,hV,hs⟩ := mem_comap.mp h
  obtain ⟨s,ε,hε,hb⟩ :=
    ((schwartz_withSeminorms ℂ (Points k) ℂ).mem_nhds_iff 0 V).mp hV
  let J := insert (0,0) s
  refine ⟨J,by simp [J],ε,hε,fun f hf => hs ?_⟩
  apply hb
  rw [Seminorm.mem_ball,sub_zero]
  refine lt_of_le_of_lt (Seminorm.finset_sup_apply_le (jetSum_nonneg J f.val) ?_) hf
  exact fun ij hij => Finset.single_le_sum
    (f:=fun t : ℕ × ℕ => SchwartzMap.seminorm ℂ t.1 t.2 f.val)
    (fun _ _ => apply_nonneg _ _) (Finset.mem_insert_of_mem hij)

variable {ι : Type}

structure Costs (Q : ι → localTests k n → ℝ) : Prop where
  closed : ∀ i t, IsClosed {f | Q i f ≤ t}
  sub : ∀ i f g, Q i (f-g) ≤ Q i f + Q i g
  scale : ∀ i (z : ℂ) f, Q i (z • f) = ‖z‖ * Q i f

variable {Q : ι → localTests k n → ℝ}

lemma Costs.disk (h : Costs Q) (hp : ∀ f, ∃ C, ∀ i, Q i f ≤ C) :
    ∃ (J : Jets) (m : ℕ) (ε : ℝ), (0,0) ∈ J ∧ 0 < ε ∧
      ∀ f : localTests k n, jetSum J f.val < ε → ∀ i, Q i f ≤ 2*m := by
  let S (m : ℕ) := ⋂ i, {f | Q i f ≤ m}
  have hc (m : ℕ) : IsClosed (S m) := isClosed_iInter fun i => h.closed i _
  have he : ⋃ m, S m = univ := by
    apply eq_univ_of_forall
    intro f
    obtain ⟨C,hc⟩ := hp f
    obtain ⟨m,hm⟩ := exists_nat_ge C
    exact mem_iUnion.mpr ⟨m,mem_iInter.mpr fun i => (hc i).trans hm⟩
  letI := local_baire k n
  obtain ⟨m,f,hf⟩ := nonempty_interior_of_iUnion_of_closed hc he
  have hu : (fun g : localTests k n => g+f) ⁻¹' (S m) ∈ 𝓝 0 :=
    (continuousAt_id.add continuousAt_const).preimage_mem_nhds
      (by simpa using (mem_interior_iff_mem_nhds.mp hf))
  obtain ⟨J,hj,ε,hε,hu⟩ := open_disk hu
  refine ⟨J,m,ε,hj,hε,fun g hg i => ?_⟩
  have h₁ : Q i (g+f) ≤ m := mem_iInter.mp (hu _ hg) i
  have h₂ : Q i f ≤ m := mem_iInter.mp (interior_subset hf) i
  have ht := h.sub i (g+f) f
  rw [add_sub_cancel_right] at ht
  exact ht.trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)

theorem Costs.bound (h : Costs Q) (hp : ∀ f, ∃ C, ∀ i, Q i f ≤ C) :
    ∃ (J : Jets) (M : ℕ), ∀ (f : localTests k n) i, Q i f ≤ M * jetSum J f.val := by
  obtain ⟨J,m,ε,hj,he,hu⟩ := h.disk hp
  obtain ⟨M,hM⟩ := exists_nat_ge (4*m/ε)
  refine ⟨J,M,fun f i => ?_⟩
  by_cases hf : f.val = 0
  · have h₀ := h.scale i 0 f
    simp only [zero_smul,norm_zero,zero_mul] at h₀
    rw [show f = 0 from Subtype.ext hf,h₀]
    exact mul_nonneg (Nat.cast_nonneg _) (jetSum_nonneg _ _)
  have hj' := jetSum_pos hj hf
  let r := ε / (2 * jetSum J f.val)
  have hr : 0 < r := by unfold r; positivity
  have hs : jetSum J ((r:ℂ) • f).val < ε := by
    simp only [Submodule.coe_smul,jetSum,map_smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr,← Finset.mul_sum]
    change r * jetSum J f.val < ε
    dsimp [r]
    field_simp
    linarith
  have ht := hu _ hs i
  rw [h.scale,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hM hj'.le)
  apply le_of_mul_le_mul_left _ hr
  refine ht.trans_eq ?_
  dsimp [r]
  field_simp
  ring

end ChargeLimit.Ordered
