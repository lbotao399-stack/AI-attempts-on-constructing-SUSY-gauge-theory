import ChargeLimit.PeriodCalculus

/-! The 2 by 2 reflected positivity tests for the thin-word
argument follow from the same finite Gram measurements as the
rest of the Euclidean construction. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Heat.Period
open VacuumSign
open scoped InnerProductSpace
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {M : ℕ → Entries D} {r : ℕ → D} {i : ℕ → ℕ}
open Flat
variable {N : ℕ} {g₄ : Current} {P : ℝ → ℝ} {C L : ℝ}
variable {Y : ℕ → Measurements} {E : ℕ → ℝ}

abbrev Clock (D : Type) := ℝ → (ℝ → ℝ) → D

def Calibration (M : ℕ → Entries D) (Y : ℕ → Measurements) (J : Clock D) :=
  ∀ R, 1 ≤ R → ∀ k, TimeTest k → Tendsto
    (fun n => (Y n).gram R k - (M n (J R k) (J R k)).re) atTop (𝓝 0)

structure Mixed (M : ℕ → Entries D) (v : (ℝ → ℝ) → D) (w : ℝ)
    (b f : ℝ → ℝ) : Prop where
  norm : ContinuousOn b (Ioi 0)
  mixed : ContinuousOn f (Ioi 0)
  read : ∀ k, TimeTest k → ∃ y,
    Tendsto (fun n => (M n y y).re) atTop (𝓝 (cross b k k)) ∧
    Tendsto (fun n => w * (M n (v k) y).re) atTop (𝓝 (cross f k k))

lemma real_form (h : Gram G) (u v : D) (x y w : ℝ) :
    0 ≤ Flat.form (w^2) (G u u).re (G v v).re (w * (G u v).re) x y := by
  have hp := h.positive (((x*w:ℝ):ℂ) • u + (y:ℂ) • v)
  have ha : (G v u).re = (G u v).re := by
    rw [← h.adjoint,Complex.star_def,Complex.conj_re]
  simp only [map_add,LinearMap.add_apply,map_smulₛₗ,LinearMap.smul_apply,
    RingHom.id_apply,smul_eq_mul] at hp
  simp only [Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul,ha] at hp
  unfold Flat.form
  linarith only [hp]

variable {J : Clock D}

theorem ReadsGram.current (a : ReadsGram M G) (h : Measured Y E g₄ P N C L)
    (hc : Calibration M Y J) {R : ℝ} (hr : 1 ≤ R) (k : ℝ → ℝ) (hk : TimeTest k) :
    (G (J R k) (J R k)).re = cross (reflectedPair (normalized fixed) g₄ R) k k := by
  have ht := (h.gram R hr k hk).sub (a.real (J R k) (J R k))
  exact (sub_eq_zero.mp (tendsto_nhds_unique ht (hc R hr k hk))).symm

theorem ReadsGram.matrix (a : ReadsGram M G) (hg : Gram G)
    (h : Measured Y E g₄ P N C L) (hc : Calibration M Y J)
    {R w : ℝ} (hr : 1 ≤ R) {b f : ℝ → ℝ} (hm : Mixed M (J R) w b f) :
    MatrixTest (w^2) (reflectedPair (normalized fixed) g₄ R) b f := by
  refine ⟨h.inversion.pair_cont fixed_shape (zero_lt_one.trans_le hr),hm.norm,hm.mixed,?_⟩
  intro k hk x y
  obtain ⟨v,hv,hu⟩ := hm.read k hk
  rw [← a.current h hc hr k hk,← tendsto_nhds_unique (a.real v v) hv,
    ← tendsto_nhds_unique ((a.real (J R k) v).const_mul w) hu]
  exact real_form hg _ _ _ _ _

end ChargeLimit.Heat.Period
