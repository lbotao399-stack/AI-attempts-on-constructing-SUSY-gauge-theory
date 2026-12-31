import ChargeLimit.Flux
import ChargeLimit.Trace

/-! The vacuum coefficient of the supercurrent variation, with the
normalization of Step 30. Identifying this coefficient with a limit
of derivatives of twisted finite-volume ratios is a separate input. -/
noncomputable section
open Paper MeasureTheory Filter Metric
open scoped Topology InnerProductSpace
namespace ChargeLimit.Physical.Cells
variable {T : QuantumTheory} {z y : ℂ}

/-- A choice of clock has no effect on the local response. -/
theorem clock_odd (V : Kinematics T) (J : Current T) (h : Profile)
    {G : Test → Op T} (ho : OddForm T G) {f : Test} (hf : HasCompactSupport (⇑f)) :
    ∀ᶠ n in atTop, δ (J.J h n) (G f) (-1) = δ (J.J standard n) (G f) (-1) := by
  induction ho generalizing f with
  | zero => simp
  | field l hl =>
    obtain ⟨r,hr⟩ := (show IsCompact (tsupport f) from hf).exists_bound_of_continuousOn
      (f:=id) continuousOn_id
    have hs : Within 0 (max 1 r) f := fun x hx => by
      simpa using (hr x hx).trans (le_max_right _ r)
    obtain ⟨k,hk⟩ := J.plateau V h standard
    filter_upwards [length_top.eventually (eventually_ge_atTop (k * max 1 r))] with n hn
    have he := hk _ (le_max_left _ _) n n hn hn l f hs
    rw [hl] at he
    exact LinearMap.ext he
  | add _ _ ih ik =>
    filter_upwards [ih hf,ik hf] with n hn kn
    rw [δ_add,δ_add _ _ _ (-1),hn,kn]
  | smul b _ ih =>
    filter_upwards [ih hf] with n hn
    rw [δ_scale,δ_scale _ _ (-1),hn]
  | conj _ ih =>
    apply ih
    change IsCompact (tsupport (mirror f))
    rwa [mirror_support]

lemma supported_tile : tile standard ∈ supported 4 := by
  intro x hx
  apply mem_closedBall_zero_iff.mpr
  simpa using standard_support x hx

def responseValue (V : Kinematics T) (J K : Op T) : ℂ := anti V J K

lemma responseValue_eq (V : Kinematics T) (J K : Op T) :
    responseValue V J K = anti V J K := rfl

def coefficient (V : Kinematics T) (z y : ℂ) (α : Fin 2) (μ β : Fin 4) : ℂ :=
  responseValue V (T.supercurrent z y 3 (Fin.castAdd 2 α) (standard 11))
    (currentStar T z y μ β (tile standard))

lemma diagonal_anti (V : Kinematics T) (P : Paired T) :
    (responseValue V (P.left (standard 11)) (P.right (tile standard))).re = reading P V := by
  rw [responseValue_eq,anti_eq]
  rfl

lemma anti_congr (V : Kinematics T) {J K A : Op T} (he : δ J A (-1) = δ K A (-1)) :
    anti V J A = anti V K A := congrArg (expectation V) he

lemma direct_J (c : conserved T z y) (α : Fin 2) (h : Profile) (n : ℕ) :
    (direct c α).J h n = T.supercurrent z y 3 (Fin.castAdd 2 α) (h n) := rfl

lemma currents_left (V : Kinematics T) (z y : ℂ) (α : Fin 2) :
    (currents V z y α).left = T.supercurrent z y 3 (Fin.castAdd 2 α) := rfl

lemma currents_right (V : Kinematics T) (z y : ℂ) (α : Fin 2) :
    (currents V z y α).right = currentStar T z y 3 (Fin.castAdd 2 α) := rfl

theorem coefficient_diag (V : Kinematics T) (z y : ℂ) (α : Fin 2) :
    (coefficient V z y α 3 (Fin.castAdd 2 α)).re = reading (currents V z y α) V := by
  have h := diagonal_anti V (currents V z y α)
  rw [currents_left,currents_right] at h
  unfold coefficient
  exact h

theorem response (W : IsWightman T) (c : conserved T z y) (h : Profile)
    (α : Fin 2) (μ β : Fin 4) {f : Test} (hf : HasCompactSupport (⇑f)) :
    ∀ᶠ n in atTop, anti (kin W) ((direct c α).J h n) (currentStar T z y μ β f) =
      star (∫ x, f x) * coefficient (kin W) z y α μ β := by
  have ho := star_odd T z y μ β
  have hm : HasCompactSupport (⇑(f - (∫ x, f x) • tile standard)) :=
    hf.sub (HasCompactSupport.smul_left (f:=fun _ : X => (∫ x, f x)) (tile_compact standard))
  filter_upwards [clock_odd (kin W) (direct c α) h ho hf,
    odd_zero_mass c W α ho hm (no_mass f),
    odd_at (kin W) (direct c α) ho supported_tile] with n he hz ht
  have h₁ := anti_congr (kin W) he
  have h₂ := anti_congr (kin W) ht
  rw [show innerIndex 4 = 11 by rfl,direct_J] at h₂
  rw [ho.sub (kin W),star_scale (kin W),map_sub,map_smul,smul_eq_mul,sub_eq_zero,source] at hz
  rw [coefficient,responseValue_eq,h₁,h₂,hz]

/-- No unbounded operators are applied to a limit. The integer cutoff
below is fixed once a support ball for the one insertion is known. -/
theorem response_at (W : IsWightman T) (c : conserved T z y)
    (α : Fin 2) (μ β : Fin 4) {f : Test} {N : ℕ} (hf : f ∈ supported N) :
    anti (kin W) (source c α (innerIndex N)) (currentStar T z y μ β f) =
      star (∫ x, f x) * coefficient (kin W) z y α μ β := by
  obtain ⟨n,hn,he⟩ := ((odd_at (kin W) (direct c α) (star_odd T z y μ β) hf).and
    (response W c standard α μ β (supported.compact hf))).exists
  rw [source]
  exact (anti_congr (kin W) hn).trans he

def timeTrace (V : Kinematics T) (z y : ℂ) (h : Profile) (f : Test) (n : ℕ) : ℝ :=
  ∑ α : Fin 2, (anti V (T.supercurrent z y 3 (Fin.castAdd 2 α) (h n))
    (currentStar T z y 3 (Fin.castAdd 2 α) f)).re

/-- The trace of the time-component variation is 4e, in Step 30
normalization. This only defines the traced local vacuum coefficient. -/
def VacuumEnergy (V : Kinematics T) (z y : ℂ) (e : ℝ) : Prop :=
  ∀ (h : Profile) (f : Test), HasCompactSupport (⇑f) → (∫ x, f x) = 1 →
    ∀ᶠ n in atTop, timeTrace V z y h f n = 4*e

lemma diagonal_sum (V : Kinematics T) (z y : ℂ) :
    (∑ α : Fin 2, (coefficient V z y α 3 (Fin.castAdd 2 α)).re) = trace V z y := by
  simp only [coefficient_diag,trace]

lemma timeTrace_eq (V : Kinematics T) (c : conserved T z y) (h : Profile) (f : Test) (n : ℕ)
    (hn : ∀ α : Fin 2, anti V ((direct c α).J h n) (currentStar T z y 3 (Fin.castAdd 2 α) f) =
       coefficient V z y α 3 (Fin.castAdd 2 α)) :
    timeTrace V z y h f n = trace V z y := by
  unfold timeTrace
  rw [← diagonal_sum]
  simp only [direct_J] at hn
  simp only [hn]

theorem normalized (W : IsWightman T) (c : conserved T z y)
    (h : Profile) {f : Test} (hf : HasCompactSupport (⇑f)) (hm : (∫ x, f x) = 1) :
    ∀ᶠ n in atTop, timeTrace (kin W) z y h f n = trace (kin W) z y := by
  filter_upwards [eventually_all.mpr fun α : Fin 2 =>
    response W c h α 3 (Fin.castAdd 2 α) hf] with n hn
  simp only [hm,star_one,one_mul] at hn
  exact timeTrace_eq (kin W) c h f n hn

theorem energy_iff (W : IsWightman T) (c : conserved T z y) {e : ℝ} :
    VacuumEnergy (kin W) z y e ↔ trace (kin W) z y = 4*e := by
  constructor
  · intro he
    obtain ⟨n,h₁,h₂⟩ := ((normalized W c standard (tile_compact standard) (tile_integral standard)).and
      (he standard _ (tile_compact standard) (tile_integral standard))).exists
    exact h₁.symm.trans h₂
  · intro he h f hf hm
    rw [← he]
    exact normalized W c h hf hm

theorem energy_nonneg (W : IsWightman T) (c : conserved T z y) {e : ℝ}
    (he : VacuumEnergy (kin W) z y e) : 0 ≤ e := by
  linarith [(energy_iff W c).mp he,trace_nonneg (kin W) z y]

theorem energy_unique (W : IsWightman T) (c : conserved T z y) :
    ∃! e, VacuumEnergy (kin W) z y e := by
  refine ⟨trace (kin W) z y / 4,(energy_iff W c).mpr (by ring),?_⟩
  intro e he
  linarith [(energy_iff W c).mp he]

theorem energy_criterion (W : IsWightman T) (D : WordDomain W) (c : conserved T z y)
    {e : ℝ} (he : VacuumEnergy (kin W) z y e) :
    (∃! p : Charge T × Charge T, LimitPair (kin W) c p.1 p.2) ↔ e = 0 := by
  rw [charge_criterion (base W) D c,(energy_iff W c).mp he]
  simp

end ChargeLimit.Physical.Cells
