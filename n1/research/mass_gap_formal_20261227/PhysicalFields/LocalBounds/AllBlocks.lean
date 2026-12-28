import LocalBounds.InwardLocal
import LocalBounds.OffsetLimit
/-! No small-energy restriction is needed to identify the eight
products at a fixed nonzero spacelike separation. Only the starting
index of the common time-window sequence depends on the separation. -/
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
variable {σ : ℝ} {x₀ : ℕ → ℝ → physicalSite q z w}

theorem Compose.ordered_cauchy_all (loc : F.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents F ℓ v x₀)
    (he : 0 < e) (i : Fin 8) (hr : 0 < σ) :
    CauchySeq (siteBlock v x₀ x₀ e i σ) := by
  obtain ⟨k,hk⟩ := rayFloor_small hr
  obtain ⟨d,hd⟩ := inward_order g q.positive loc hw hu ℓ
  obtain ⟨K,hK⟩ := hd k
  let W := orderedWord g q.positive F (ℓ (siteTag i false)) (ℓ (siteTag i true)) w σ
  have a : Tendsto (fun j => cutAt s e (W (k+j))) atTop
      (𝓝 (wordValue s (fun j => W (k+j)) e)) := cauchy_lim ((hK i σ hk).2 e he).1
  have eq : siteBlock v x₀ x₀ e i σ = fun j => cutAt s e (W j) := by
    funext j
    rw [siteBlock,siteWord,first_component F ℓ hx,second_component F ℓ hx]
    rfl
  rw [eq]
  have h : Tendsto (fun j => cutAt s e (W j)) atTop
      (𝓝 (wordValue s (fun j => W (k+j)) e)) :=
    (tendsto_add_atTop_iff_nat k).mp (by simpa only [add_comm] using a)
  exact h.cauchySeq

theorem Compose.restored_cauchy_all (loc : F.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents F ℓ v x₀)
    (he : 0 < e) (i : Fin 8) (hr : 0 < σ) :
    CauchySeq (siteBlock 0 x₀ x₀ e i σ) := by
  let C (k : Fin 8) (j : ℕ) :=
    correctionSlot (cutAt s e) (x₀ j (σ/2)) (x₀ j (-(σ/2))) k
  have single (i : Fin 4) (r : ℝ) : CauchySeq (fun j => cutAt s e
      (siteRead g q.positive (F.point (ℓ i)) j (coordinates (r • w)))) :=
    (site_cut_limit g q.positive (F.point (ℓ i)) he _).cauchySeq
  have hb (r : ℝ) : CauchySeq (fun j => cutAt s e (x₀ j r).b) := by
    simp only [(hx _ _).2.2.2]
    exact single 3 r
  have ha (r : ℝ) : CauchySeq (fun j => cutAt s e (x₀ j r).a) := by
    simp only [(hx _ _).2.1]
    exact single 1 r
  have hc (r : ℝ) : CauchySeq (fun j => cutAt s e (x₀ j r).e) := by
    simp only [(hx _ _).2.2.1]
    exact single 2 r
  have zero : CauchySeq (fun _ : ℕ => (0 : Op H)) := cauchySeq_const _
  have aux : ∀ k, CauchySeq (C k) := check_eight (fun k => CauchySeq (C k))
    (hb _) (hb _) zero zero (ha _) (ha _) (hc _) (hc _)
  have lim := (cauchy_lim (ordered_cauchy_all loc hw hu hx he i hr)).add
    ((cauchy_lim (aux i)).const_smul v)
  exact (lim.congr (fun j =>
    (restore_slots (cutAt s e) (x₀ j (σ/2)) (x₀ j (-(σ/2))) v i).symm)).cauchySeq

#print axioms XuGap.Compose.ordered_cauchy_all
#print axioms XuGap.Compose.restored_cauchy_all
end XuGap
