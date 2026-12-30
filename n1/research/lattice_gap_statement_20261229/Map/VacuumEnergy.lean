import LatticeGap.Nodes
import XuGap.OriginalU05EnergyActualSelection851

/-! `VacuumEnergyZero` from upstream's selection of a coupling and of periods.

`P k x` is the programme whose trajectory uses the periods `k` (a sequence of regulators) and the
coupling `x`. The open hypothesis `read` says that the energy of a limit theory is a multiple of
the limit of the finite vacuum energies along the chosen sequence. The other hypotheses are those of
`originalU05EnergyActualSelection851`. -/

noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped InnerProductSpace
open XuGap.NativeSchwartz

namespace LatticeGap.U05

variable {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
  (e κ H : ℕ → ℕ → A → ℝ) (u : ℕ → ℕ → ℝ) (k : ℕ) {ρ C a b θ C0 C1 : ℝ}

theorem vacuumEnergyZero (hk : 0 < k) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hu : ∀ i l, 0 ≤ u i l)
    (hBase : ∀ i < k, ∃ B : ℝ, ∀ l, u i l ≤ B) (ha : 0 < a) (hb : 0 ≤ b)
    (hkappa : ∀ i l, ∀ᵐ x ∂μ, a ≤ κ i l x ∧ κ i l x ≤ b)
    (he : ∀ i l, Integrable (e i l) μ)
    (hke : ∀ i l, Integrable (fun x => κ i l x * e i l x) μ)
    (hkn : ∀ i l, Integrable (fun x => κ i l x * max (-e i l x) 0) μ)
    (htrace : ∀ i l, |∫ x, 4 * κ i l x * e i l x ∂μ| ≤ u i l)
    (hθ : 0 < θ) (hC0 : 0 ≤ C0)
    (hExpInt : ∀ i l, Integrable (fun x => Real.exp (θ * H i l x)) μ)
    (hExp : ∀ i l, ∫ x, Real.exp (θ * H i l x) ∂μ ≤ C1)
    (hUpper : ∀ i l, ∀ᵐ x ∂μ, max (-e i l x) 0 ≤ C0 * Real.exp ((θ / 2) * H i l x))
    (hLow : ∀ K ε : ℝ, 0 < ε → ∀ᶠ i in (atTop : Filter ℕ), ∀ l, ∀ᵐ x ∂μ,
      H i l x ≤ K → max (-e i l x) 0 ≤ ε)
    (hRec : ∀ i l, u (i + k) l ≤ ρ * (u i (l + 1) + C * originalU05EnergyNegSup851 μ e i))
    (hMeas : ∀ i l, Measurable (H i l)) (good : A → Prop) (hgood : ∀ᵐ x ∂μ, good x) (hμ : μ ≠ 0)
    (P : (ℕ → ℕ) → A → Programme)
    /- Open: every expectation in `EnergyZero` is a multiple of the limit of the finite energies. -/
    (read : ∀ (ns : ℕ → ℕ) (x : A), StrictMono ns → good x → ∀ s : Selection (P ns x).R,
      ∀ (α' : Fin 2) (ν : Fin 4) (α : Fin 2) (g f : Test) (ρ τ r : ℝ), InDiamond ρ g →
        2 * ρ + τ < r → ChargeProfile τ r f → ∃ c : ℂ,
          Tendsto (fun n => c * (e (ns (s.p n)) 0 x : ℂ)) atTop
            (𝓝 (let T := ((P ns x).limit s).T
              ⟪(T.Ω : T.H), ((T.field (T.Jb 0 α') f * T.field (T.J ν α) g +
                T.field (T.J ν α) g * T.field (T.Jb 0 α') f) T.Ω : T.H)⟫_ℂ))) :
    ∃ (ns : ℕ → ℕ) (x : A), StrictMono ns ∧ good x ∧ (P ns x).VacuumEnergyZero := by
  obtain ⟨ns, hns, x, hx, -, j, hj, -, h⟩ := originalU05EnergyActualSelection851 μ e κ H u k hk hρ hρ'
    hu hBase ha hb hkappa he hke hkn htrace hθ hC0 hExpInt hExp hUpper hLow hRec hMeas good hgood hμ
  refine ⟨ns ∘ j, x, hns.comp hj, hx, fun s α' ν α g f ρ τ r hg hr hf => ?_⟩
  obtain ⟨c, hc⟩ := read _ x (hns.comp hj) hx s α' ν α g f ρ τ r hg hr hf
  have h0 := ((Complex.continuous_ofReal.tendsto 0).comp (h.comp s.hp.tendsto_atTop)).const_mul c
  exact tendsto_nhds_unique hc (by simpa [Function.comp_def] using h0)


end LatticeGap.U05
