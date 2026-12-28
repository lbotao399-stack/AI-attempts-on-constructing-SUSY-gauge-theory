import EdgeProbes
import ConeCovariance

/-! # Compression commutes with the mixed product and its spacelike boundary -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z w : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {L ι : Type} [Group L] [TopologicalSpace L]
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C₀ : MultipletChart Z₀ F}
    {m₀ : Motion s} {g₀ : Generators m₀} {Λ : Type*} {P₀ : PointFamily m₀ Λ}
    (q : Charges g₀ P₀.grade)


open Continuum (hookTests Point space)
variable {A B : Point s} {v : ℂ} {U T : V}

open UniformGradient
variable {φ one : V} {z₀ : Z} {w : Momentum} {ℓ : Fin 4 → Λ}
    {x : ℕ → ℝ → physicalSite q z₀ w}

omit [CompleteSpace H] in
theorem edge_end_nested (J : JointSpectrum H) (x : FourMomentum) (h : d ≤ e) :
    J.read (external_wave x e) * J.cut d = J.read (external_wave x d) * J.cut d := by
  unfold JointSpectrum.cut
  rw [← J.mul (external_bounded _ _) (energySymbol_bounded _),
    ← J.mul (external_bounded _ _) (energySymbol_bounded _)]
  apply congrArg J.read
  funext p
  by_cases a : p.1 ≤ d
  · simp only [external_wave,min_eq_right a,min_eq_right (a.trans h)]
  simp [energySymbol,a]

theorem edge_order_nested (C₀ : MultipletChart Z₀ F) (x : FourMomentum) (v : V)
    (h : d ≤ e) (f : ℝ) :
    J.cut d * ordered_pair C₀ v x e f * J.cut d = ordered_pair C₀ v x d f := by
  have a : J.cut d * J.read (external_wave x e) * J.cut e =
      J.read (external_wave x d) * J.cut d := by
    rw [← (J.cut_comm (external_bounded x e) d).eq,mul_assoc,J.nested h,edge_end_nested J x h]
  have b : J.cut e * J.read (external_wave x e) * J.cut d =
      J.cut d * J.read (external_wave x d) := by
    rw [← (J.cut_comm (external_bounded x e) e).eq,mul_assoc,cut_right J h,
      edge_end_nested J x h,(J.cut_comm (external_bounded x d) d).eq]
  calc
    _ = (J.cut d * J.read (external_wave x e) * J.cut e) * C₀.full v f *
        J.read (euclidean_wave x) * C₀.full v f *
        (J.cut e * J.read (external_wave x e) * J.cut d) := by
      simp only [ordered_pair,middle_product,mul_assoc]
    _ = _ := by rw [a,b]; simp only [ordered_pair,middle_product,mul_assoc]

theorem edge_cap_nested (C₀ : MultipletChart Z₀ F) (φ : V) (z₀ : Z)
    (h : d ≤ e) (t : ℝ) {u : Momentum} (hu : 0 < u 0) :
    J.cut d * cap_product C₀ φ z₀ e t u * J.cut d = cap_product C₀ φ z₀ d t u := by
  have a : 0 < (ordered_coordinates t u).1 := by
    rw [ordered_components]
    exact mul_pos (Real.exp_pos _) hu
  have b (f : ℝ) := mixed_limit C₀ (F.rayCurrent (components (bar z₀))) φ _ a.ne' f
  apply tendsto_nhds_unique (((b e).const_mul (J.cut d)).mul_const (J.cut d))
  apply (b d).congr'
  filter_upwards with i
  simp only [ordered_mixed,mul_sub,sub_mul,edge_order_nested _ _ _ h]

def edge_trace (C₀ : MultipletChart Z₀ F) (φ : V) (z₀ : Z) (w : Momentum)
    (f : ℝ → ℝ → Op H) : Prop :=
  ∀ d, 0 < d → ∀ t, ∀ {u : ℝ → Momentum}, Tendsto u (𝓝[>] (0:ℝ)) (𝓝 w) →
    (∀ᶠ i in 𝓝[>] (0:ℝ), 0 < u i 0) →
      Tendsto (fun i => cap_product C₀ φ z₀ d t (u i)) (𝓝[>] (0:ℝ)) (𝓝 (f d t))

theorem edge_trace_nested {f : ℝ → ℝ → Op H} (ht : edge_trace C₀ φ z₀ w f)
    (h₀ : w 0 = 0) (hd : 0 < d) (h : d ≤ e) (t : ℝ) :
    J.cut d * f e t * J.cut d = f d t := by
  let u := fun s : ℝ => w + s • EuclideanSpace.single (0:Fin 4) (1:ℝ)
  have hu : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 w) := by
    have a : Continuous u := by unfold u; fun_prop
    simpa [u] using (a.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hp : ∀ᶠ i in 𝓝[>] (0:ℝ), 0 < u i 0 := by
    filter_upwards [self_mem_nhdsWithin] with i hi
    simpa [u,h₀] using (show 0 < i from hi)
  apply tendsto_nhds_unique (((ht e (hd.trans_le h) t hu hp).const_mul (J.cut d)).mul_const (J.cut d))
  apply (ht d hd t hu hp).congr'
  filter_upwards [hp] with i hi
  exact (edge_cap_nested C₀ φ z₀ h t hi).symm

#print axioms XuGap.EnergyUnits.edge_end_nested
#print axioms XuGap.EnergyUnits.edge_order_nested
#print axioms XuGap.EnergyUnits.edge_cap_nested
#print axioms XuGap.EnergyUnits.edge_trace_nested

end EnergyUnits
end XuGap
