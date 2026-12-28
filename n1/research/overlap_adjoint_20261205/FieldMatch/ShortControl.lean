import ShortPolar

/-! # Reflected test with no growth hypothesis on the remainder or its coefficients -/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} [MeasurableSpace L] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {φ one : V} {v : ℂ} {encode : Hook.S → τ} {z : UniformGradient.Z}
    {hz : det z (perp z) = 1} {ℓ : Fin 4 → Λ} {w : Momentum}
variable {A q} (D : GradedLabels A P q encode)

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {x : ℕ → ℝ → physicalSite q z w}
    (W : ∀ i, DescendantWord C φ l (components z) i)

def shortTest (J : JointSpectrum H) (Ω : H) (U V : ℝ → ℝ → H →L[ℂ] H) : Prop :=
  (∃ B p : ℝ, 0 ≤ B ∧ 0 < p ∧ heatBound J Ω (U-V) B p) ∨
  ∃ (C a ε p : ℝ) (D L : ℕ), 0 ≤ C ∧ 0 < p ∧
    4*a+2*ε+4*p ≤ (D:ℝ)+1/2 ∧ 4*a+2*ε+4*p ≤ (L:ℝ)+1/2 ∧
    heatNested J Ω U V (heatPrice C a ε D L)

theorem short_test_bound {Ω : H} {U V : ℝ → ℝ → H →L[ℂ] H} (hg : J.cut 0 Ω = Ω)
    (hc : heatCompatible J (U-V)) (test : shortTest J Ω U V) :
    ∃ B p : ℝ, 0 ≤ B ∧ 0 < p ∧ heatBound J Ω (U-V) B p := by
  rcases test with h|⟨C,a,ε,p,D,L,hC,hp,hd,hl,hn⟩
  · exact h
  exact ⟨_,p,Real.sqrt_nonneg _,hp,heat_nested_rate hg hc hn hC hd hl⟩

include D in
theorem short_control (same : q.physical = Z.fields.susy)
    (split : splitTests C encode) (loc : (resolved P).Local g q.positive hookTests)
    (cyclic : ((resolved P).build g q.positive hookTests loc).HilbertCyclic)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents (resolved P) ℓ v x)
    (hs : P.parity (ℓ 0) = false) (ha : P.parity (ℓ 1) = true)
    (test : shortTest J s.Ω (heatPair x) (heatPolar W w)) :
    ∃ p : ℝ, 0 < p ∧ ∀ δ : ℝ, 0 < δ → δ < p →
      ∃ b : ℕ, heatControl J (heatPair x - heatPolar W w) δ b := by
  obtain ⟨cut,hg,time⟩ := heat_shared P q same
  have bands := fun d (hd : 0 < d) => cut d hd.le
  have hm := heat_measured_net D same split loc cyclic
  have fields (t : ℝ) (_ht : 0 ≤ t) : heatField (resolved P) q true
      ((1/2) * Real.exp (-t)) ((heatPair x - heatPolar W w) t) := by
    apply heat_pair_difference (P := resolved P) (q := q) (U := heatPair x) (V' := heatPolar W w)
    · exact heat_inward (P := resolved P) (q := q) loc hw hu hx hs ha t
    · exact heat_from_label D same split (heat_odd W t w) (by positivity)
  have hc := heat_field_compatible bands fields
  obtain ⟨B,p,hB,hp,h⟩ := short_test_bound hg hc test
  have base : shortPrice (heatPair x) := short_pair (P := resolved P) (q := q) loc hw hu hx ha
  obtain ⟨U,fd,hs',mem⟩ := short_space D W same split w
  obtain ⟨A,N,n,_,price⟩ := short_difference loc hg bands time hm hs' mem hp hB base hc h
  have local' := heat_short_physical loc hg bands time fields
  refine ⟨p,hp,fun δ hδ hδp => ?_⟩
  obtain ⟨b,eb⟩ := exists_nat_gt (4*(N+δ))
  exact ⟨n+b,heat_ope hc hm local' (by norm_num) h hδp hδ price eb⟩

include D in
theorem short_error (same : q.physical = Z.fields.susy)
    (split : splitTests C encode) (loc : (resolved P).Local g q.positive hookTests)
    (cyclic : ((resolved P).build g q.positive hookTests loc).HilbertCyclic)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents (resolved P) ℓ v x)
    (hs : P.parity (ℓ 0) = false) (ha : P.parity (ℓ 1) = true)
    (test : shortTest J s.Ω (heatPair x) (heatPolar W w)) :
    ∀ d, 0 < d → spatial_error W w d (inwardU x d) := by
  obtain ⟨p,hp,h⟩ := short_control D W same split loc cyclic hw hu hx hs ha test
  obtain ⟨_,_,k⟩ := h (p/2) (half_pos hp) (half_lt_self hp)
  exact fun _ hd => norm_spatial_error W (k _ hd)

#print axioms XuGap.EnergyUnits.short_test_bound
#print axioms XuGap.EnergyUnits.short_control
#print axioms XuGap.EnergyUnits.short_error

end EnergyUnits
end XuGap
