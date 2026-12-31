import ChargeLimit.PeriodMixed

/-! A finite time-band identity with distinct temporal and
spatial readings. Recover both orientations and the weak
slab equation before taking the large spatial radius. -/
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

structure Bands where
  caps : ℝ → ℝ → ℝ → ℝ
  sides : ℝ → ℝ → ℝ → ℝ

def Balance (d : ℕ → ℝ) (U : ℕ → Bands) (ψ : VacuumSign.Profile)
    (F T : ℝ → ℝ → ℝ) (V : Fin 3 → Current) :=
  ∀ᶠ R in atTop, ∀ a b : ℝ, 0 < a → a < b →
    Tendsto (fun n => d n + (U n).caps R a b - (U n).sides R a b) atTop (𝓝 0) ∧
    Tendsto (fun n => (U n).caps R a b) atTop (𝓝 (edge (F R - T R) a b)) ∧
    Tendsto (fun n => (U n).sides R a b) atTop
      (𝓝 (∫ u in (0:ℝ)..b, faceRead ψ V R u * shelf a b u))

theorem Balance.slab {d : ℕ → ℝ} {U : ℕ → Bands} {ψ : VacuumSign.Profile}
    {F T : ℝ → ℝ → ℝ} {V : Fin 3 → Current} {z : ℝ}
    (h : Balance d U ψ F T V) (hz : Tendsto d atTop (𝓝 z)) :
    WeakSlab z ψ F T V := by
  filter_upwards [h] with R hr
  intro a b ha hb
  obtain ⟨hw,hf,hv⟩ := hr a b ha hb
  linarith only [tendsto_nhds_unique ((hz.add hf).sub hv) hw]

def BandTest (M : ℕ → Entries D) (J : Clock D) (N : ℕ)
    (d : ℕ → ℝ) (U : ℕ → Bands) :=
  ∃ (K : ℕ) (ρ w c l : ℝ) (ψ : VacuumSign.Profile) (H : Current) (F T : ℝ → ℝ → ℝ)
      (V : Fin 3 → Current) (a : Fin 3 → ℝ),
    Average ψ ∧ TwoSided H K (3*radiusPower K N) ρ c l ∧
    (∀ i, Remote (V i) ρ (2*radiusPower K N) (a i)) ∧
    (∀ᶠ R in atTop, Mixed M (J R) w (VacuumSign.pair (spread ψ R) H) (F R) ∧
      Mixed M (J R) w (VacuumSign.pair (spread ψ R) (reverseOrder H)) (T R)) ∧
    Balance d U ψ F T V

theorem ReadsGram.thin (a : ReadsGram M G) (hg : Gram G)
    (h : Measured Y E g₄ P N C L) {J : Clock D} (hc : Calibration M Y J)
    {d : ℕ → ℝ} {U : ℕ → Bands} {z : ℝ}
    (ht : BandTest M J N d U) (hz : Tendsto d atTop (𝓝 z)) :
    TestedWord N g₄ z := by
  obtain ⟨K,ρ,w,c,l,ψ,H,F,T,V,b,hp,hw,hv,hm,hu⟩ := ht
  refine ⟨K,ρ,w^2,c,l,ψ,H,F,T,V,b,sq_nonneg _,hp,hw,hv,?_,hu.slab hz⟩
  filter_upwards [hm,eventually_ge_atTop (1:ℝ)] with R hr hR
  exact ⟨a.matrix hg h hc hR hr.1,a.matrix hg h hc hR hr.2⟩

end ChargeLimit.Heat.Period
