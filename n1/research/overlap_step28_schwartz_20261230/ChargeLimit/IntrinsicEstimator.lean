import ChargeLimit.IntrinsicLibrary
import ChargeLimit.IntrinsicPool
import ChargeLimit.IntrinsicGraph

/-! No successful index or lower bound is an input to the finite
estimator. Its entire stencil is fixed before observing the theory. -/
noncomputable section
open Paper Filter FourierTransform
open scoped SchwartzMap Topology FourierTransform
namespace ChargeLimit.Intrinsic
open Physical Ordered Tubes Born
open Reconstruction (Patch Envelope envelope_iff envelope_of_spectral)
open Coordinates (Stage nested nested_iff nested_of_limits Track)
variable {k : ℕ} {D E : Data} {L K : Regulators} {B : TestFamily} {P : Patch k}
variable {z y w : ℂ} {F G : Data → ℂ}
variable (B : TestFamily) (U : Patch 2) (V : Patch 3)

def batch (L : Regulators) (s : Stage) (j : ℕ) : Six :=
  finiteSix U V L (library B j) s

def estimator (L : Regulators) (s : Stage) : ℂ × ℂ × ℝ :=
  pool s.1 (batch B U V L s)

theorem estimate_signed (h : ChargedLaw L z y w Interacting) :
    (∀ᶠ s in nested, Ready s.1 (batch B U V L s)) ∧
    Tendsto (estimator B U V L) nested (𝓝 (positive z y w)) :=
  pool_limit (a:=fun j => sample L.table (library B j)) (r:=batch B U V L)
    (m:=Prod.fst) (tendsto_fst.mono_left curry_le_prod)
    (fun j => finite_six U V (bounded h) (library B j))
    (fun j => system h (library B j)) (contains_good h B)

theorem shared_schedule (hb : BoundedLimit L) :
    ∃ σ : ℕ → Stage, StrictMono (Prod.fst ∘ σ) ∧ StrictMono (Prod.snd ∘ σ) ∧
      ∀ z y w, ChargedLaw L z y w Interacting → ∀ m : ℕ → ℕ, Tendsto m atTop atTop →
      (∀ᶠ n in atTop, Ready (m n) (batch B U V L (σ n))) ∧
      Tendsto (fun n => pool (m n) (batch B U V L (σ n))) atTop (𝓝 (positive z y w)) := by
  obtain ⟨σ,hx,hy,hr⟩ := schedule U V B hb
  refine ⟨σ,hx,hy,fun z y w h m hm => ?_⟩
  exact pool_limit (a:=fun j => sample L.table (library B j)) (r:=fun n => batch B U V L (σ n))
    hm (fun j => hr (library B j)) (fun j => system h (library B j)) (contains_good h B)

theorem estimate_canonical (h : ChargedLaw L z y w Interacting) :
    Tendsto (estimator B U V L) nested (𝓝 (canonical B L.table).triple) := by
  obtain ⟨i,he,hg⟩ := select_good h B
  have hs := system h i
  rw [canonical,he,Option.map_some,Option.getD_some,Six.triple,hs.decode_z hg,
    hs.decode_y hg,hs.norm hg]
  exact (estimate_signed B U V h).2

end ChargeLimit.Intrinsic
