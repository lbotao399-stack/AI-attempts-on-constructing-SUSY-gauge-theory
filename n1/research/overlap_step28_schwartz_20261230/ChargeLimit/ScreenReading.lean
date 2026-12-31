import ChargeLimit.ScreenScore
import ChargeLimit.ScreenPanel

/-! Finite evaluation of the estimated triple and of its weighted Ward error using the very same resolution and cutoff. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Ordered Physical LatticeWard GNS
variable {L : Regulators} {B : TestFamily} {D E : Data}
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}
open Reconstruction (Patch Envelope envelope_iff envelope_of_spectral)
open Coordinates (Stage nested)
open Intrinsic (estimator finite finite_limit accessible accessible_eq accessible_momentum)
variable {A : ∀ k, Patch k}

variable {p : Triple} {g : Filter Stage}

def fit (B : TestFamily) (A : ∀ k, Patch k) (L : Regulators) : Stage → Triple :=
  estimator B (A 2) (A 3) L

def reading (B : TestFamily) (A : ∀ k, Patch k) (L : Regulators) (s : Stage) : ℝ :=
  partialCost B (panel A L s) (fit B A L s) s.1

theorem cost_congr {m' : Word → ℂ} (h : Coincide m m') :
    cost B m p = cost B m' p := by
  have he : test B m p = test B m' p :=
    funext fun j => congrArg Complex.ofReal (number_congr h p (library B j))
  rw [cost,cost,he]

lemma limit_of_fit (hb : BoundedLimit L) (hg : g ≤ nested)
    (hp : Tendsto (fit B A L) g (𝓝 p)) :
    Tendsto (reading B A L) g (𝓝 (cost B L.table.moment p)) := by
  have he : Wordwise g (panel A L) (clip L.table.moment) :=
    fun b => (panel_limit A hb b).mono_left hg
  have hn : Tendsto Prod.fst g atTop :=
    (tendsto_fst.mono_left curry_le_prod).mono_left hg
  rw [← cost_congr (clip_eq L.table.moment)]
  exact cost_limit B he hp hn

theorem limits (B : TestFamily) (A : ∀ k, Patch k) (h : ChargedLaw L z y w Interacting) :
    Tendsto (fit B A L) nested (𝓝 (Intrinsic.positive z y w)) ∧
      Tendsto (reading B A L) nested (𝓝 0) := by
  have ht := (Intrinsic.estimate_signed B (A 2) (A 3) h).2
  have hp : 0 < (Intrinsic.positive z y w).2.2 := norm_pos_iff.mpr (Born.law_nonzero h)
  have hb := Intrinsic.bounded h
  have hv : cost B L.table.moment (Intrinsic.positive z y w) = 0 :=
    (cost_iff hb hp).mpr (Intrinsic.ward_of_law (Born.rephase h) B)
  refine ⟨ht,?_⟩
  rw [← hv]
  exact limit_of_fit hb le_rfl ht

end ChargeLimit.Screen
