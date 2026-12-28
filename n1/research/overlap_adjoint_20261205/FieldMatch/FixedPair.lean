import FixedPrice

/-! # Equivalence for the actual odd spatial pair without any power in the separation -/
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

include D in
theorem fixed_pair_iff (same : q.physical = Z.fields.susy)
    (split : splitTests C encode) (loc : (resolved P).Local g q.positive hookTests)
    (cyclic : ((resolved P).build g q.positive hookTests loc).HilbertCyclic)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents (resolved P) ℓ v x)
    (hs : P.parity (ℓ 0) = false) (ha : P.parity (ℓ 1) = true) :
    let R' := heatPair x - heatPolar W w
    ((∃ n, fixedScalar J s.Ω R' n) ↔ ∃ b, fixedControl J R' b) ∧
    ((∃ n, fixedVacuum (s.Ω:H) R' n) ↔ ∃ b, fixedControl J R' b) := by
  intro R'
  obtain ⟨cut,hg,time⟩ := heat_shared P q same
  have bands := fun d (hd : 0 < d) => cut d hd.le
  have hm := heat_measured_net D same split loc cyclic
  have fields (t : ℝ) (_ht : 0 ≤ t) : heatField (resolved P) q true
      ((1/2) * Real.exp (-t)) ((heatPair x - heatPolar W w) t) := by
    apply heat_pair_difference (P := resolved P) (q := q) (U := heatPair x) (V' := heatPolar W w)
    · exact heat_inward (P := resolved P) (q := q) loc hw hu hx hs ha t
    · exact heat_from_label D same split (heat_odd W t w) (by positivity)
  have hc := heat_field_compatible bands fields
  have base : shortPrice (heatPair x) := short_pair (P := resolved P) (q := q) loc hw hu hx ha
  obtain ⟨U,fd,hs',mem⟩ := short_space D W same split w
  have loc' := heat_short_physical loc hg bands time fields
  have toV : (∃ n, fixedScalar J s.Ω R' n) → ∃ n, fixedVacuum (s.Ω:H) R' n :=
    fun ⟨_,h⟩ => ⟨_,fixed_test_vacuum hg hc (fixed_scalar_test hg hc h)⟩
  have toC : (∃ n, fixedVacuum (s.Ω:H) R' n) → ∃ b, fixedControl J R' b := by
    rintro ⟨k,h⟩
    obtain ⟨A,N,n,_,price⟩ := fixed_price loc hg bands time hm hs' mem base h
    obtain ⟨b,hb⟩ := exists_nat_gt (4*(N+1))
    have gap : 4*(N+1) < ((b+k:ℕ):ℝ) := by
      rw [Nat.cast_add]
      exact hb.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg k))
    exact ⟨_,fixed_ope hc hm loc' (by norm_num) h price gap (by omega)⟩
  have toS : (∃ b, fixedControl J R' b) → ∃ n, fixedScalar J s.Ω R' n :=
    fun ⟨_,h⟩ => ⟨_,fixed_necessary hg hc h⟩
  exact ⟨⟨toC ∘ toV,toS⟩,⟨toC,toV ∘ toS⟩⟩

def reflectedTest (J : JointSpectrum H) (Ω : H) (U V : ℝ → ℝ → H →L[ℂ] H) : Prop :=
  shortTest J Ω U V ∨ ∃ n, fixedScalar J Ω (U-V) n

include D in
theorem fixed_reflected (same : q.physical = Z.fields.susy)
    (split : splitTests C encode) (loc : (resolved P).Local g q.positive hookTests)
    (cyclic : ((resolved P).build g q.positive hookTests loc).HilbertCyclic)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents (resolved P) ℓ v x)
    (hs : P.parity (ℓ 0) = false) (ha : P.parity (ℓ 1) = true)
    (test : reflectedTest J s.Ω (heatPair x) (heatPolar W w)) :
    ∃ b, fixedControl J (heatPair x - heatPolar W w) b := by
  rcases test with h|h
  · obtain ⟨p,hp,k⟩ := short_control D W same split loc cyclic hw hu hx hs ha h
    obtain ⟨b,ctrl⟩ := k (p/2) (half_pos hp) (half_lt_self hp)
    obtain ⟨cut,_,_⟩ := heat_shared P q same
    have bands := fun d (hd : 0 < d) => cut d hd.le
    have fields (t : ℝ) (_ht : 0 ≤ t) : heatField (resolved P) q true
        ((1/2) * Real.exp (-t)) ((heatPair x - heatPolar W w) t) := by
      apply heat_pair_difference (P := resolved P) (q := q) (U := heatPair x) (V' := heatPolar W w)
      · exact heat_inward (P := resolved P) (q := q) loc hw hu hx hs ha t
      · exact heat_from_label D same split (heat_odd W t w) (by positivity)
    have hc := heat_field_compatible bands fields
    exact ⟨_,fixed_from_rate hc (half_pos hp) ctrl⟩
  exact (fixed_pair_iff D W same split loc cyclic hw hu hx hs ha).1.mp h

include D in
theorem fixed_error (same : q.physical = Z.fields.susy)
    (split : splitTests C encode) (loc : (resolved P).Local g q.positive hookTests)
    (cyclic : ((resolved P).build g q.positive hookTests loc).HilbertCyclic)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents (resolved P) ℓ v x)
    (hs : P.parity (ℓ 0) = false) (ha : P.parity (ℓ 1) = true)
    (test : reflectedTest J s.Ω (heatPair x) (heatPolar W w)) :
    ∀ d, 0 < d → spatial_error W w d (inwardU x d) := by
  obtain ⟨_,_,_,_,h⟩ := fixed_reflected D W same split loc cyclic hw hu hx hs ha test
  exact fun _ hd => norm_spatial_error W (h _ hd)

#print axioms XuGap.EnergyUnits.fixed_pair_iff
#print axioms XuGap.EnergyUnits.fixed_reflected
#print axioms XuGap.EnergyUnits.fixed_error

end EnergyUnits
end XuGap
