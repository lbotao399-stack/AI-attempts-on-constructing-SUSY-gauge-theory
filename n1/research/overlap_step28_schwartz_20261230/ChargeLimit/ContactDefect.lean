import ChargeLimit.ContactSubtract
import ChargeLimit.FastLimits

/-! The reference counterterm is the continuum diagonal measure times
the actual cutoff amplitude. The two are evaluated on the same test. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology

variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {u β : ι → ℝ} {z : ι → ℂ}
variable {c : SU2 → ℝ} {i k : Fin 4} {A B : ι → ℂ}
variable {m j : ℕ}

def lift : (𝓢(Points 1,ℂ) →L[ℂ] ℂ) →L[ℂ] Dual := Cubes.diagonal.precomp ℂ

variable {F : ι → Dual}

def Exact (l : Filter ι) (n : ι → ℕ+) (u : ι → ℝ) (F : ι → Dual) (A : ι → ℂ) : Prop :=
  ∀ᶠ r in l, ∀ f, F r f = A r * Cubes.quadrature (n r) (u r) (Cubes.diagonal f)

lemma Exact.rewrite (h : Exact l n u F A) :
    subtract F A =ᶠ[l] (fun r => lift (Cubes.defect 1 (n r) (u r) (A r))) := by
  filter_upwards [h] with r hr
  apply ContinuousLinearMap.ext
  intro f
  change (F r - A r • delta) f =
    Cubes.defect 1 (n r) (u r) (A r) (Cubes.diagonal f)
  rw [_root_.sub_apply,_root_.smul_apply,smul_eq_mul,hr,Cubes.defect_apply,mul_sub,
    Cubes.diagonal_integral,delta_apply]
  rfl

theorem Exact.subtracts (h : Exact l n u F A) (hs : Cubes.Scaling l n u)
    (ha : Tendsto (fun r => ‖A r‖ * u r ^ m) l (𝓝 0))
    (hv : Tendsto (fun r => ‖A r‖ * (2 / ((n r:ℝ)*u r))^j) l (𝓝 0)) :
    Tendsto (subtract F A) l (𝓝 0) := by
  have he := lift.continuous.continuousAt.tendsto.comp (hs.fast 1 ha hv)
  rw [map_zero] at he
  exact he.congr' h.rewrite.symm

theorem Protected.exact (h : Protected l n u c) (β : ι → ℝ) (z : ι → ℂ) (i k : Fin 4) :
    Exact l n u (distributionAt n u β c z i k) (weight n u β c z i k) := by
  filter_upwards [h.window] with r hr
  exact fun f => scaled h.cutoff hr _ _ _ _ _ f

theorem Channel.exact {L : Regulators} {b : ℕ → ℂ} (h : Channel L i k b) :
    Exact atTop L.N L.a (L.functional (doublet i k)) b :=
  Eventually.of_forall fun r f => h.samples f r

end ChargeLimit.Contact
