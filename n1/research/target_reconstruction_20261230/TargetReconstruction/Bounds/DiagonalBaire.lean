import TargetReconstruction.Bounds.Nodes

/-! Uniform boundedness and passage to a limit in one test function. -/

namespace TargetReconstruction.Bounds.Diagonal
open Paper Filter CutoffProof Function
open scoped Topology Uniformity SchwartzMap
noncomputable section

variable {R : Type} [AddCommGroup R] [Module ℂ R]
variable {k : ℕ} {K : Fin k → Set Space} {T : ℕ → Word R → ℂ}

/-- A bound for each fixed word, with its own starting index. -/
def PointBound (T : ℕ → Word R → ℂ) (K : Fin k → Set Space) : Prop :=
  ∀ v g, Fits K g → ∃ B : ℝ, ∀ᶠ n in atTop, ‖T n (word v g)‖ ≤ B

lemma fits_update {g : Fin k → Test} (hg : Fits K g) (j : Fin k)
    {f : Test} (hf : tsupport f ⊆ K j) : Fits K (update g j f) := by
  intro l
  by_cases h : l = j
  · subst l
    rwa [update_self]
  · rw [update_of_ne h]
    exact hg l

/-- The two-term identity in `Multi` defines a linear map. -/
def linear (F : R → ℂ) (h : ∀ (z : ℂ) x y, F (z • x + y) = z * F x + F y) :
    R →ₗ[ℂ] ℂ where
  toFun := F
  map_add' x y := by simpa only [one_smul, one_mul] using h 1 x y
  map_smul' z x := by
    have h0 : F 0 = 0 := by
      have e : F 0 = F 0 + F 0 := by simpa only [one_smul, add_zero, one_mul] using h 1 0 0
      exact add_left_cancel (e.symm.trans (add_zero _).symm)
    simpa only [add_zero, h0, RingHom.id_apply, smul_eq_mul] using h z x 0

private def slotMap {U : Word R → ℂ} (h : Multi U K)
    (v : Fin k → R) {g : Fin k → Test} (hg : Fits K g) (j : Fin k)
    (hK : IsClosed (K j)) : supported (K j) →L[ℂ] ℂ where
  toLinearMap := linear (fun f : supported (K j) => U (word v (update g j f.val)))
    (fun z x y => h.test v g hg j z x y ((mem_supported hK x).mp x.property)
      ((mem_supported hK y).mp y.property))
  cont := (h.continuous v g hg j).comp
    (continuous_subtype_val.subtype_mk fun x => (mem_supported hK _).mp x.property)

/-- Replace the terms preceding multilinearity by zero. -/
lemma equicontinuous_slot (hm : ∀ᶠ n in atTop, Multi (T n) K) (hb : PointBound T K)
    (v : Fin k → R) {g : Fin k → Test} (hg : Fits K g) (j : Fin k)
    (hK : IsClosed (K j)) :
    ∃ F : ℕ → supported (K j) → ℂ, Equicontinuous F ∧
      ∀ᶠ n in atTop, ∀ f, F n f = T n (word v (update g j f.val)) := by
  classical
  let X := supported (K j)
  letI := XuGap.NativeSchwartz.test_complete Space
  letI : CompleteSpace X := (closed_supported (K j)).completeSpace_coe
  letI : IsUniformAddGroup X := inferInstanceAs (IsUniformAddGroup X.toAddSubgroup)
  letI : (𝓤 Test).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  letI : (𝓤 X).IsCountablyGenerated :=
    inferInstanceAs (𝓤 ↥(X : Set Test)).IsCountablyGenerated
  let L (n : ℕ) : X →L[ℂ] ℂ := if h : Multi (T n) K then slotMap h v hg j hK else 0
  have he : ∀ᶠ n in atTop, ∀ f : X, L n f = T n (word v (update g j f.val)) := by
    filter_upwards [hm] with n hn f
    dsimp only [L]
    rw [dif_pos hn]
    rfl
  refine ⟨fun n f => L n f, UniformEquicontinuous.equicontinuous ?_, he⟩
  refine (norm_withSeminorms ℂ ℂ).banach_steinhaus (𝓕 := L) ?_
  intro _ f
  obtain ⟨B, hB⟩ := hb v _ (fits_update hg j ((mem_supported hK _).mp f.property))
  apply IsBoundedUnder.bddAbove_range (f := fun n => ‖L n f‖)
  refine ⟨B, ?_⟩
  change ∀ᶠ n in atTop, ‖L n f‖ ≤ B
  filter_upwards [he, hB] with n hn hBn
  rwa [hn f]

def Converges (u : ℕ → ℂ) : Prop := ∃ z, Tendsto u atTop (𝓝 z)

lemma Converges.congr {u w : ℕ → ℂ} (h : Converges u) (he : u =ᶠ[atTop] w) :
    Converges w := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, hz.congr' he⟩

/-- Equicontinuity extends pointwise convergence from a dense sequence. -/
lemma converge_dense {X : Type} [TopologicalSpace X] {F : ℕ → X → ℂ}
    (he : Equicontinuous F) {d : ℕ → X} (hd : DenseRange d)
    (hc : ∀ r, Converges fun n => F n (d r)) (x : X) :
    Converges fun n => F n x := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have hδ : 0 < ε / 3 := by positivity
  have hnear := Metric.equicontinuousAt_iff_right.mp (he x) _ hδ
  obtain ⟨_, hy, r, rfl⟩ := mem_closure_iff_nhds.mp (hd x) _ hnear
  obtain ⟨z, hz⟩ := hc r
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq _ hδ
  refine ⟨N, fun m hm n hn => ?_⟩
  refine (dist_triangle4 (F m x) (F m (d r)) (F n (d r)) (F n x)).trans_lt ?_
  have h := add_lt_add (add_lt_add (hy m) (hN m hm n hn)) (hy n)
  rw [dist_comm (F n (d r)) (F n x)]
  exact h.trans_eq (by ring)

private lemma limit_identity {a b c : ℕ → ℂ} {x y w z : ℂ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    (hc : Tendsto c atTop (𝓝 w)) (he : ∀ᶠ n in atTop, a n = z * b n + c n) :
    x = z * y + w :=
  tendsto_nhds_unique (ha.congr' he) ((tendsto_const_nhds.mul hb).add hc)

/-- The pointwise limit inherits both identities and separate continuity. -/
lemma multi_limit (hK : ∀ j, IsClosed (K j)) (hm : ∀ᶠ n in atTop, Multi (T n) K)
    (hb : PointBound T K) {S : Word R → ℂ}
    (hc : ∀ v g, Fits K g → Tendsto (fun n => T n (word v g)) atTop (𝓝 (S (word v g)))) :
    Multi S K where
  label v g hg j z x y := limit_identity (hc _ g hg) (hc _ g hg) (hc _ g hg)
    (hm.mono fun _ hn => hn.label v g hg j z x y)
  test v g hg j z x y hx hy := by
    have hxy : tsupport (z • x + y) ⊆ K j :=
      (mem_supported (hK j) _).mp ((supported (K j)).add_mem
        ((supported (K j)).smul_mem z ((mem_supported (hK j) _).mpr hx))
        ((mem_supported (hK j) _).mpr hy))
    exact limit_identity (hc v _ (fits_update hg j hxy)) (hc v _ (fits_update hg j hx))
      (hc v _ (fits_update hg j hy)) (hm.mono fun _ hn => hn.test v g hg j z x y hx hy)
  continuous v g hg j := by
    obtain ⟨F, he, heq⟩ := equicontinuous_slot hm hb v hg j (hK j)
    have ht : Tendsto F atTop (𝓝 fun f : supported (K j) => S (word v (update g j f.val))) := by
      refine tendsto_pi_nhds.mpr fun f => ?_
      exact (hc v _ (fits_update hg j ((mem_supported (hK j) _).mp f.property))).congr'
        (heq.mono fun _ hn => (hn f).symm)
    let u : {f : Test // tsupport f ⊆ K j} → supported (K j) :=
      fun f => ⟨f.val, (mem_supported (hK j) _).mpr f.property⟩
    have hu : Continuous u := continuous_subtype_val.subtype_mk _
    exact (ht.continuous_of_equicontinuous he).comp hu

end
end TargetReconstruction.Bounds.Diagonal
