import XuGap.RotationNeighborhood

/-!
# Choosing the cap lifts continuously at the pole
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap Pointwise
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}

/-- A single choice works in every neighborhood of the identity.
Continuity is needed only at the pole. -/
theorem choose_at_pole {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y] {y : Y}
    (P : ℝ × ℝ → Y → Prop) (h0 : P 0 y) (hp : ∀ x, ∃ z, P x z)
    (hs : ∀ U ∈ 𝓝 y, ∀ᶠ a in 𝓝 (0 : ℝ × ℝ), ∃ z ∈ U, P a z) :
    ∃ f : ℝ × ℝ → Y, f 0 = y ∧ ContinuousAt f 0 ∧ ∀ a, P a (f a) := by
  classical
  obtain ⟨U,hu,hU⟩ := (𝓝 y).exists_antitone_seq
  have hmem (n : ℕ) : U n ∈ 𝓝 y := hU.mpr ⟨n,Subset.rfl⟩
  let T (x : ℝ × ℝ) (n : ℕ) := ∃ z ∈ U n, P x z
  have hz (x : ℝ × ℝ) (hx : x ≠ 0) : ∃ n : ℕ, (1/2:ℝ)^n < ‖x‖ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num)).eventually (gt_mem_nhds (norm_pos_iff.mpr hx))).exists
  let N (x : ℝ × ℝ) := if h : x ≠ 0 then Nat.find (hz x h) else 0
  have hchoice (x : ℝ × ℝ) : ∃ z, P x z ∧ (x = 0 → z = y) ∧
      ∀ n ≤ N x, T x n → z ∈ U n := by
    by_cases h : x = 0
    · subst x
      exact ⟨y,h0,fun _ => rfl,fun n _ _ => mem_of_mem_nhds (hmem n)⟩
    by_cases h' : ∃ n ≤ N x, T x n
    · obtain ⟨k,hk,hk'⟩ := h'
      obtain ⟨z,hu',hz'⟩ := (show T x (Nat.findGreatest (T x) (N x)) from
        Nat.findGreatest_spec hk hk')
      exact ⟨z,hz',fun he => (h he).elim,fun _ hn ht =>
        hu (Nat.le_findGreatest hn ht) hu'⟩
    obtain ⟨z,hz'⟩ := hp x
    exact ⟨z,hz',fun he => (h he).elim,fun n hn ht => (h' ⟨n,hn,ht⟩).elim⟩
  choose f hf using hchoice
  refine ⟨f,(hf 0).2.1 rfl,?_,fun x => (hf x).1⟩
  rw [ContinuousAt,(hf 0).2.1 rfl]
  apply tendsto_def.mpr
  intro V hv
  obtain ⟨n,hn⟩ := hU.mp hv
  filter_upwards [hs _ (hmem n),Metric.ball_mem_nhds (0 : ℝ × ℝ)
    (by positivity : 0 < (1/2:ℝ)^n)] with x he hx
  by_cases h : x = 0
  · subst x
    exact hn (by rw [(hf 0).2.1 rfl]; exact mem_of_mem_nhds (hmem n))
  apply hn
  apply (hf x).2.2 n _ he
  rw [Metric.mem_ball,dist_zero_right] at hx
  have hN : (1/2:ℝ)^(N x) < ‖x‖ := by
    simp only [N,dif_pos h]
    exact Nat.find_spec (hz x h)
  by_contra! ht
  exact (not_le_of_gt (hN.trans hx)) (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht.le)

variable [IsTopologicalGroup L] [LocallyCompactSpace L] [SecondCountableTopology L]

theorem LorentzAction.rotation_chart (A : LorentzAction S L)
    (hc : ∀ p, Continuous fun g => A.momentum g p) :
    ∃ f : ℝ × ℝ → L, f 0 = 1 ∧ ContinuousAt f 0 ∧
      ∀ a, A.momentum (f a) = spatialTurn (capTurn a.1 a.2).symm := by
  apply choose_at_pole (y := (1:L)) (fun a g => A.momentum g =
    spatialTurn (capTurn a.1 a.2).symm)
  · funext p
    rw [A.unitMomentum]
    change p = (p.1,(capTurn 0 0).symm p.2)
    rw [capTurn_inv_zero]
  · exact fun a => A.rotation _ (capTurn_inv_det a.1 a.2)
  exact fun _ hu => A.small_rotation hc hu

#print axioms XuGap.choose_at_pole
#print axioms XuGap.LorentzAction.rotation_chart

end XuGap
