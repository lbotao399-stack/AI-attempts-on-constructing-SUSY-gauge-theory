import BoostColumns
import PointMatch
import FourPowers
import LocalBounds.VariationWeight

/-!
# Point weights under the same Hilbert spin action
-/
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
    {T : SL2 → H ≃ₗᵢ[ℂ] H} {I : Finset UniformGradient.Chart} {p : Probe I}

def spinMatch (B : SpinKinematics Z.action) (T : SL2 → H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ h : SL2, ∃ r : L, B.matrix r = (↑(h⁻¹) : Mat2)ᵀ.mulVecLin ∧
    ∀ x, T h x = (Z.action.motion r).W x

theorem weight_from_spin (spin : spinMatch B T) {u : V} {a : Λ} {i : Bool} {j : ℝ}
    (test : compactMatch q C i u a) (par : SingleParity F i u)
    (cov : ∀ e : ℝ, 0 < e → ∀ r : L,
      B.matrix r = (↑((Compose.spinBoost (rayAxis p.spinor) e)⁻¹) : Mat2)ᵀ.mulVecLin →
      ∀ x y, C.point u x y =
        packetWeight j e * C.point u (Z.action.transform r x) (Z.action.transform r y)) :
    spinWeight T (rayAxis p.spinor) j ((resolved P).point a) := by
  apply point_weight q test par
  intro e he x y x' y' hx hy
  obtain ⟨r,mat,act⟩ := spin (Compose.spinBoost (rayAxis p.spinor) e)
  have a₀ : Z.action.transform r x = x' := Subtype.ext ((act x).symm.trans hx)
  have a₁ : Z.action.transform r y = y' := Subtype.ext ((act y).symm.trans hy)
  rw [cov e he.1 r mat,a₀,a₁]

theorem scalar_packet (k : ScalarIdentity F one) (unit : C.normalizedUnit one)
    (invar : ∀ r, A.act r φ = φ) (v : ℂ) (e : ℝ) (r : L)
    (x y : J.resolution.smooth) :
    C.point (φ-v • one) x y =
      packetWeight 0 e * C.point (φ-v • one) (Z.action.transform r x) (Z.action.transform r y) := by
  have d (i l : J.resolution.smooth) :
      C.point (φ-v • one) i l = C.point φ i l - v * ⟪i,l⟫_ℂ := by
    rw [sub_eq_add_neg,← neg_smul,C.point_add,C.point_scale,C.unit_entry k unit,
      neg_mul,sub_eq_add_neg]
  have h := A.point r φ x y
  rw [invar] at h
  rw [d,d,Z.action.transform_inner,h]
  simp [packetWeight]

include A in
theorem field_packet {u : V} {r : L} {j e : ℝ} (cov : A.act r u = packetWeight j e • u)
    (x y : J.resolution.smooth) :
    C.point u x y =
      packetWeight j e * C.point u (Z.action.transform r x) (Z.action.transform r y) := by
  have h := A.point r u x y
  rw [cov,C.point_scale] at h
  exact h

include A in
theorem spin_packets (p : Probe I) {e : ℝ} (he : 0 < e) {r : L}
    (mat : B.matrix r = (↑((Compose.spinBoost (rayAxis p.spinor) e)⁻¹) : Mat2)ᵀ.mulVecLin) :
    let u := components (bar p.spinor)
    let y := components p.spinor
    let b := F.movingPrimitive p.w u (components (perp p.spinor)) (R (dottedQuartic u))
    A.act r (F.rayCurrent u) = packetWeight (3/2) e • F.rayCurrent u ∧
    A.act r (F.oneForm p.w y) = packetWeight (1/2) e • F.oneForm p.w y ∧
    A.act r b = packetWeight 2 e • b := by
  have a := boost_columns p.normalized.1 he
  dsimp only at a
  rw [← mat] at a
  have off := fixed_offset p he mat
  have c₃ : (Real.sqrt e : ℂ)^3 = packetWeight (3/2) e := by
    rw [pow_succ,pow_two,← packet_half he,← packet_add,← packet_add]
    norm_num
  have c₄ : (Real.sqrt e : ℂ)^4 = packetWeight 2 e := by
    rw [pow_succ,c₃,← packet_half he,← packet_add]
    norm_num
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [A.current,a.1,F.current_scale,c₃]
  · have h := A.velocity r p.w (components (bar p.spinor))
    rw [a.1,off,conj_real_smul,columns_bar,map_smul] at h
    rw [packet_half he,h]
  have h := A.primitive a.1 a.2 (Real.sqrt_pos.mpr he).ne' p.w
  rw [off,columns_bar,columns_perp,c₄] at h
  exact h

#print axioms XuGap.EnergyUnits.weight_from_spin
#print axioms XuGap.EnergyUnits.scalar_packet
#print axioms XuGap.EnergyUnits.field_packet
#print axioms XuGap.EnergyUnits.spin_packets
end EnergyUnits
end XuGap
