import ChargeLimit.SpectralCode
import ChargeLimit.TwoLines

/-! Line uniqueness from spectral support on just the ket under consideration. The bra is arbitrary. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

def Forward (W : SectorBase T) (v : T.H) :=
  ∀ f ∈ outside, (translations W).smear f v = 0

variable {v : T.H}

lemma coefficient_cont (W : SectorBase T) (u v : T.H) :
    Continuous (coefficient (T:=T) u v) :=
  continuous_const.inner ((translations W).cont v)

lemma Forward.pair (h : Forward W v) (u : T.H) (f : Test) (hf : f ∈ outside) :
    (∫ a, f a * coefficient (T:=T) u v a) = 0 := by
  have he := ((innerSL ℂ u).restrictScalars ℝ).integral_comp_comm
    ((translations W).integrable f v)
  rw [← Spectral.Rep.smear_apply,h f hf,map_zero] at he
  change (∫ a : X, ⟪u,f a • T.poincare a 1 v⟫_ℂ) = 0 at he
  simp_rw [inner_smul_right] at he
  exact he

lemma Forward.line (h : Forward W v) (u : T.H) {b : X} (hb : Future b) (a : X) :
    Spectrum.Positive (fun t => coefficient (T:=T) u v (a + t • b)) :=
  fun _ hg ho => Spectrum.separate b hg (coefficient_cont W u v)
    (coefficient_bound u v) (fun k => h.pair u _ (plane_zero hb hg ho k)) a

theorem Forward.zero (h : Forward W v) (u : T.H) {b : X} (hb : Future b)
    (a : X) {x : ℝ} (hx : ∀ᶠ t in 𝓝 x, coefficient (T:=T) u v (a + t • b) = 0) :
    coefficient (T:=T) u v a = 0 := by
  have he := zero_at_origin ((coefficient_cont W u v).comp
    (show Continuous (fun t : ℝ => a + t • b) by fun_prop))
    (fun _ => coefficient_bound u v _) (h.line u hb a) hx
  simpa using he

end ChargeLimit.OneField
