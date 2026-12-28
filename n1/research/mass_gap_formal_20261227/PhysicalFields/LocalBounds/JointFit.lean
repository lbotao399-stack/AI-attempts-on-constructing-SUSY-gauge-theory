import LocalBounds.FittedSpin
import LocalBounds.RayLimit
import LocalBounds.BandRemainder
import LocalBounds.MatrixTail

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

variable {I E : Type} {P : Separated I V}

def Compose.combinedMeasurement (Y : Fin 2 → I → ℝ → ℂ) (B : I → ℝ → ℂ)
    (u : Fin 2 → ℂ) (j : I) (t : ℝ) : ℂ :=
  u 0 * Y 0 j t + u 1 * Y 1 j t + B j t

theorem Compose.combined_fit (W : Fin 2 → AngularWord P Unit)
    (G : AngularWord P E) (u : Fin 2 → ℂ) (b : E) :
    fixedImage (localExpansion W G u b) ∧
    probeFit P (combinedMeasurement (fun i => (W i).test ()) (G.test b) u)
      (localExpansion W G u b) := by
  have im := fixed_image_add (fixed_image_add (fixed_image_smul (word_image (W 0) ()) (u 0))
    (fixed_image_smul (word_image (W 1) ()) (u 1))) (word_image G b)
  have fit := probe_add (probe_add (probe_scale (u 0) (word_fit (W 0) ()))
    (probe_scale (u 1) (word_fit (W 1) ()))) (word_fit G b)
  unfold combinedMeasurement localExpansion
  simp only [Fin.sum_univ_two]
  exact ⟨im,fit⟩

def Compose.measuredBand (F : PointFamily m Λ) (label : Bool → V → Λ)
    (P : Separated I V) (he : 0 < e) (W : ℝ → ℕ → Ops D) (C : I → ℝ → ℂ) : Prop :=
  ∃ X : ℝ → V, fixedImage X ∧ probeFit P C X ∧
    bandRemainder s he W (fun t => sampleForm F label (X t))

theorem Compose.band_from_fit (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) {W : ℝ → ℕ → Ops D} {C : I → ℝ → ℂ}
    {he : 0 < e} (source : measuredBand F label P he W C)
    {Y : ℝ → V} (im : fixedImage Y) (fit : probeFit P C Y) :
    bandRemainder s he W (fun t => sampleForm F label (Y t)) := by
  obtain ⟨X,iX,fX,b,lim,pos,err⟩ := source
  let R := readFromTests (samples_physical loc h) e
  have close := (fit_norm iX im fX fit R).norm
  rw [norm_zero] at close
  refine ⟨fun t => b t + ‖R (X t) - R (Y t)‖, ?_, ?_, ?_⟩
  · simpa only [add_zero] using lim.add close
  · filter_upwards [pos] with t ht using add_nonneg ht (norm_nonneg _)
  filter_upwards [err] with t ht
  intro u v δ hd
  filter_upwards [ht u v δ hd] with k hk
  have tri (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    simpa only [dist_eq_norm] using dist_triangle x y z
  refine (tri _ (sampleForm F label (X t) (s.cut.core he.le u) (s.cut.core he.le v)) _).trans ?_
  have hh : ‖sampleForm F label (X t) (s.cut.core he.le u) (s.cut.core he.le v) -
      sampleForm F label (Y t) (s.cut.core he.le u) (s.cut.core he.le v)‖ ≤
      ‖u‖ * (‖R (X t) - R (Y t)‖ * ‖v‖) := by
    rw [← sample_form_matrix loc h he,← sample_form_matrix loc h he,← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((R (X t) - R (Y t)).le_opNorm v) (norm_nonneg _))
  exact (add_le_add hk hh).trans (le_of_eq (by ring))

#print axioms XuGap.Compose.combined_fit
#print axioms XuGap.Compose.band_from_fit
end XuGap
