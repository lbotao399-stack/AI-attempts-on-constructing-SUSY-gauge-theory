import XuGap.CommonWard
import XuGap.VacuumAtom
import XuGap.WindowColumns

/-!
# One threshold on all sectors and the full vacuum representation

The hypotheses that remain analytic are displayed. In particular
the lift consumes just the complete column tests along the chosen
sequence. A sectorwise small-o bound with no control when the sector
changes is not a substitute for this implication.
-/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal
namespace XuGap

variable {Λ X J ι κ α : Type*} [MeasurableSpace Λ] [MeasurableSpace X]
    [Fintype J] [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {H : Λ → Type*} [∀ l, NormedAddCommGroup (H l)] [∀ l, InnerProductSpace ℂ (H l)]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] {C T r : ℝ}

def sectorCut {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (S : SpatialSpectrum Y) (b : ℝ) := S.P {p | p.1 ≤ b}

theorem window_gap (S : ∀ l, SpatialSpectrum (H l)) (Z : J → SpinColumn S)
    (unit : ∀ l v, (S l).P univ v = v)
    (blocks : ∀ i (k n : ℕ), 0 < n → WindowShells (Z i) ((k:ℝ)+1) n)
    (D : ∀ l, ι → ℝ → H l →L[ℂ] H l) (grad : ∀ l, κ → ℝ → H l →L[ℂ] H l)
    (hC : 0 ≤ C) (hr : 0 < r)
    (restrict : ∀ l i x y, 0 < x → x ≤ y →
      D l i x = (sectorCut (S l) x).comp ((D l i y).comp (sectorCut (S l) x)))
    (split : ∀ l E, 0 < E → E ≤ r → ∀ m : ℕ,
      magnitude (D l) E ≤ C * (E^5 * (1/2:ℝ)^(3*m) +
        2^(2*m) * magnitude (grad l) E / E))
    (quad : ∀ l e, 0 < e → e ≤ r → ∀ a : ℕ, 2 ≤ a → ∀ n : ℕ,
      magnitude (grad l) (band e (n+1)) ≤
        C * 2^(4*a + 8*n) * (magnitude (D l) (band e n) * magnitude (D l) (band e n)) / e^4 +
        T * (1/2:ℝ)^(44*a + 40*n) * e^6)
    (lift : ∀ (l : ℕ → Λ) (j : ℕ → ℕ), Tendsto j atTop atTop →
      (∀ K, Tendsto (fun m => columnTest Z K (l m) (j m)) atTop (𝓝 0)) →
      Tendsto (fun m => magnitude (D (l m)) (trialEnergy (j m)) /
        trialEnergy (j m)^5) atTop (𝓝 0))
    (ν : Measure X) (U : ∀ l, X → H l →L[ℂ] H l) (Ω : ∀ l, H l) (u : ∀ l, α → H l)
    (HP : ∀ l, ℝ → H l →L[ℂ] H l)
    (cyclic : ∀ l, Dense (↑(Submodule.span ℂ (range (u l))) : Set (H l)))
    (ward : ∀ l d, 0 < d → 2*d ≤ r →
      WardBand ν (U l) (Ω l) (u l) (sectorCut (S l) d)
        (sectorCut (S l) (2*d)) (HP l d) (fun i => D l i (2*d)))
    (fixes : ∀ l d, 0 < d → sectorCut (S l) d (Ω l) = Ω l)
    (unique : ∀ l d, 0 < d → ∀ v, HP l d v = 0 →
      sectorCut (S l) d v ∈ Submodule.span ℂ ({Ω l} : Set (H l)))
    (spectral : ∀ l d, 0 < d → ∀ v,
      (∫⁻ p in {p : ℝ × Spatial | p.1 ≤ d}, ENNReal.ofReal p.1 ∂(S l).μ v) =
        ENNReal.ofReal (⟪v, HP l d v⟫_ℂ).re)
    (future : ∀ l, ∀ p ∈ jointSupport (S l).μ, ‖p.2‖ ≤ p.1)
    (boost : ∀ l, ∀ p ∈ jointSupport (S l).μ, ∀ b : ℝ, 0 < b →
      ∃ q ∈ jointSupport (S l).μ, q.1 = (b * (p.1 - ‖p.2‖) + (p.1 + ‖p.2‖)/b)/2)
    (η : Measure Λ) (ρ : G → Measure (ℝ × Spatial))
    (disintegrate : ∀ v, ∃ a : ∀ l, H l, ∀ A, IsOpen A →
      ρ v A = ∫⁻ l, (S l).μ (a l) A ∂η)
    (P : ℝ → G →L[ℂ] G) (Q : G →L[ℂ] G)
    (cut : ∀ b, 0 ≤ b → ∀ x, ⟪P b x,x⟫_ℂ = ↑((ρ x).real {p | p.1 ≤ b}))
    (atom : ∀ x, ⟪Q x,x⟫_ℂ = ↑((ρ x).real {0})) :
    ∃ d : ℝ, 0 < d ∧
      (∀ l, HP l d = 0 ∧
        LinearMap.range (sectorCut (S l) d).toLinearMap = Submodule.span ℂ ({Ω l} : Set (H l)) ∧
        ∀ p ∈ jointSupport (S l).μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2) ∧
      (∀ p ∈ jointSupport ρ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2) ∧
      (∀ b : ℝ, 0 ≤ b → b < d → P b = Q) := by
  have contract (l : Λ) (b : ℝ) (_ : 0 < b) : ‖sectorCut (S l) b‖ ≤ 1 :=
    (S l).contract_of_univ (unit l) (isClosed_le continuous_fst continuous_const).measurableSet
  have zero := common_compression (columnTest_small Z unit blocks) hr (fun l => sectorCut (S l))
    D grad hC contract restrict split quad lift
  obtain ⟨d,hd,sec⟩ := common_ward ν U Ω u (fun l => sectorCut (S l)) HP D (fun l => (S l).μ)
    zero cyclic ward fixes unique spectral future boost
  have cone := integrated_future η (fun l => (S l).μ) ρ (Eventually.of_forall future) disintegrate
  have gap := integrated_mass η (fun l => (S l).μ) ρ
    (Eventually.of_forall fun l => (sec l).2.2) disintegrate
  exact ⟨d,hd,sec,gap,fun b hb h =>
    low_projection_eq_atom cone gap hb h (P b) Q (cut b hb) atom⟩

#print axioms XuGap.window_gap
end XuGap
