import LocalBounds.IntegerMeasurable
import LocalBounds.IntegerDamping
import LocalBounds.WilsonImage
/-! One finite-dimensional approximation works simultaneously in
every integer band. The approximants may be chosen independently
at each radius. Only the measured bands need to be measurable. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}

local notation "OpH" => H →L[ℂ] H

variable {n : ℕ} {M : ℝ} {X : ℕ → H →L[ℂ] H}
variable {Y : ℝ → ℕ → H →L[ℂ] H}

def Compose.integerApprox (Y : ℝ → ℕ → OpH) : Prop :=
  ∃ (S : Submodule ℂ (ℕ → OpH)) (_ : FiniteDimensional ℂ S) (C δ : ℝ) (r : ℕ),
    0 ≤ C ∧ 0 < δ ∧ ∀ᶠ t in atTop, ∃ y ∈ S, integerBound (Y t - y) (C * Real.exp (-δ*t)) r

theorem Compose.integer_width (s : Sector D) (n : ℕ) (h : integerApprox Y) :
    ∃ d ≥ n, wilsonWidth (fun t => integerTable s d (Y t)) := by
  obtain ⟨S,fin,C,δ,r,_,hδ,j⟩ := h
  let d := max n r
  refine ⟨d,le_max_left _ _,S.map (integerTable s d),inferInstance,C * ∑' p, tableBound p,δ,hδ,?_⟩
  filter_upwards [j] with t ht
  obtain ⟨y,hy,e⟩ := ht
  refine ⟨integerTable s d y,⟨y,hy,rfl⟩,?_⟩
  rw [← map_sub,mul_right_comm C]
  exact integer_table_norm s (integer_raise e (le_max_right n r))

theorem Compose.integer_word (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    {R : ℝ → ℕ → Ops D} (lim : ∀ t, 0 ≤ t → integerLimit s (R t) (Y t))
    (bnd : boundedWindows Y n) (meas : ∀ k, StronglyMeasurable (fun t => Y t k))
    (app : integerApprox Y) :
    ∃ (d : ℕ) (B : WilsonWord (OpH)), integerRestored s R d B.field := by
  obtain ⟨d,hd,width⟩ := integer_width s n app
  have b := bounded_raise bnd hd
  obtain ⟨B,e⟩ := width_word (integer_local s b meas)
    (integer_measurable s b meas).aestronglyMeasurable width
  refine ⟨d+3,wilsonImage (shellDamping pos (d+3)) B,?_⟩
  have eq : (wilsonImage (shellDamping pos (d+3)) B).field =
      fun t => shellDamping pos (d+3) (integerTable s d (Y t)) := by
    funext t
    rw [wilson_image,e]
  rw [eq]
  exact integer_damped pos lim (fun t _ => bounded_at b t)

#print axioms XuGap.Compose.integer_width
#print axioms XuGap.Compose.integer_word
end XuGap
