import LocalBounds.CutReadings
/-! Compression to a smaller band preserves the same test remainder
and the same radial expansion. For U and N a single unit cut suffices.
For M it is enough to use a cofinal family of positive integer cuts. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}

variable {b : ℝ} {W : ℝ → ℕ → Ops D} {l : ℝ → D → D → ℂ}
    {n₀ : ℕ} {B₀ : ℝ → H →L[ℂ] H}

theorem Compose.subband_core (s : Sector D) (he : 0 < e) (eb : e ≤ b)
    (hb : 0 < b) (u : H) : s.cut.core hb.le (s.P e u) = s.cut.core he.le u :=
  Subtype.ext (s.nest he.le eb u)

theorem Compose.subband_remainder {hb : 0 < b}
    (h : bandRemainder s hb W l) (he : 0 < e) (eb : e ≤ b) :
    bandRemainder s he W l := by
  obtain ⟨r,tend,pos,tail⟩ := h
  refine ⟨r,tend,pos,?_⟩
  filter_upwards [pos,tail] with t ht ht'
  intro u v δ hδ
  filter_upwards [ht' (s.P e u) (s.P e v) δ hδ] with k hk
  rw [subband_core s he eb hb,subband_core s he eb hb] at hk
  have cost (x : H) : ‖s.P e x‖ ≤ ‖x‖ := s.cut.core_contract he.le x
  exact hk.trans (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (cost u) ht)
    (cost v) (norm_nonneg _) (by positivity)) le_rfl)

theorem Compose.subband_restored {hb : 0 < b}
    (h : bandRestored s hb W n₀ B₀) (he : 0 < e) (eb : e ≤ b) :
    bandRestored s he W n₀ B₀ := by
  intro t ht u v
  have lim := h t ht (s.P e u) (s.P e v)
  rw [subband_core s he eb hb,subband_core s he eb hb] at lim
  exact lim

def Compose.integerRestored (s : Sector D) (W : ℝ → ℕ → Ops D)
    (n : ℕ) (B : ℝ → H →L[ℂ] H) : Prop :=
  ∀ k : ℕ, bandRestored s (show 0 < (k:ℝ) + 1 by positivity) W n B

theorem Compose.cofinal_restored :
    integerRestored s W n₀ B₀ ↔ ∀ b, ∀ hb : 0 < b, bandRestored s hb W n₀ B₀ := by
  constructor
  · intro h b hb
    obtain ⟨k,hk⟩ := exists_nat_gt b
    exact subband_restored (h k) hb (by linarith)
  intro h k
  exact h _ _

theorem Compose.core_remainder (he : 0 < e)
    (tail : ∃ (n : ℕ) (r : ℝ → ℝ), Tendsto r atTop (𝓝 0) ∧ (∀ᶠ t in atTop, 0 ≤ r t) ∧
      formTail s W l n r) : bandRemainder s he W l := by
  obtain ⟨n,r,lim,pos,h⟩ := tail
  refine ⟨fun t => r t * (1+e)^n * (1+e)^n,?_,?_,?_⟩
  · simpa only [zero_mul] using (lim.mul_const ((1+e)^n)).mul_const ((1+e)^n)
  · filter_upwards [pos] with t ht
    positivity
  filter_upwards [pos,h] with t ht a
  intro u v δ hδ
  filter_upwards [a (s.cut.core he.le u) (s.cut.core he.le v) δ hδ] with k hk
  refine hk.trans (add_le_add ?_ le_rfl)
  calc
    _ ≤ r t * ((1 + e)^n * ‖u‖) * ((1 + e)^n * ‖v‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (core_cost s he.le n u) ht)
        (core_cost s he.le n v) (norm_nonneg _) (by positivity)
    _ = _ := by ring

#print axioms XuGap.Compose.subband_core
#print axioms XuGap.Compose.subband_remainder
#print axioms XuGap.Compose.subband_restored
#print axioms XuGap.Compose.cofinal_restored
#print axioms XuGap.Compose.core_remainder
end XuGap
