import WilsonPair
import WilsonRegular
import WilsonEmbedding

/-!
# Recover the radial words from one sharp band per radius
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z : ℂ} {X Y : Ops J.resolution.smooth}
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

variable [MeasurableSpace L] {B₀ : SpinKinematics Z₀.action}
    {R₀ : SpinSlots 1 5 →ₗ[ℂ] V} {encode : Hook.S → τ}

def reflectedExpansion (C : MultipletChart Z₀ F) (Ω : H) (p : Bool)
    (U : ℝ → ℝ → Op H) : Prop :=
  ∃ (n : ℕ) (O : Fin n → V), (∀ i, SingleParity F p (O i)) ∧
    windowDistance Ω U (wilsonLabels C O)

def wilsonRepresents (J : JointSpectrum H) (b : ℕ) (U : ℝ → ℝ → Op H)
    (W : WilsonWord (Op H)) : Prop :=
  ∀ t, 0 ≤ t → ∀ d, 0 < d → weightedCut J (b+1) d (W.field t) = U t d

open Classical in
def wilsonRepresentative (J : JointSpectrum H) (b : ℕ) (U : ℝ → ℝ → Op H) :
    WilsonWord (Op H) :=
  if h : ∃ W, wilsonRepresents J b U W then h.choose else wilsonZero

theorem wilson_represent {p : Bool} {X : ℝ → ℝ → Op H}
    (same : q.physical = Z₀.fields.susy) (split : splitTests C₀ encode)
    (loc : (resolved P₀).Local g₀ q.positive hookTests)
    (cyclic : ((resolved P₀).build g₀ q.positive hookTests loc).HilbertCyclic)
    {M₀ : SpinMultiplet C₀ B₀ R₀} (D : GradedLabels M₀ P₀ q encode)
    (data : wilsonData (resolved P₀) q p X)
    (hx : reflectedExpansion C₀ s.Ω p X) :
    ∀ᶠ b : ℕ in atTop, wilsonRepresents J b X (wilsonRepresentative J b X) := by
  obtain ⟨n,O,ho,dist⟩ := hx
  obtain ⟨c,a,r,B,ha,hr,hB,ht⟩ := (window_fit _ _ _).mp dist
  obtain ⟨orig,_,coeff,hc,δ,hd,m,ctrl⟩ := wilson_window_control D same split loc cyclic
    data.1 data.2.2 O ho c ha hr hB ht
  filter_upwards [wilson_regularize c (wilsonLabels C₀ O) orig data.1 data.2.1
    coeff hc hd ctrl] with b hb
  obtain ⟨_,W,_,hw,_⟩ := hb
  have ex : ∃ W, wilsonRepresents J b X W := ⟨W,hw⟩
  rw [wilsonRepresentative,dif_pos ex]
  exact ex.choose_spec

def reflectedRays (C : MultipletChart Z₀ F) (Ω : H) (φ : V) (w : Momentum) : Prop :=
  reflectedExpansion C Ω true (wilsonN C φ (1,0) w) ∧
    reflectedExpansion C Ω true (wilsonN C φ (0,1) w)

def reflectedPair (C : MultipletChart Z₀ F) (φ : V) (b : ℕ) (w : Momentum) (z : Z) :=
  wilsonPair (wilsonRepresentative J b (wilsonN C φ (1,0) w))
    (wilsonRepresentative J b (wilsonN C φ (0,1) w)) z

theorem wilson_rays (same : q.physical = Z₀.fields.susy)
    (loc : (resolved P₀).Local g₀ q.positive hookTests)
    (M₀ : SpinMultiplet C₀ B₀ R₀) (tens : M₀.tensorFields)
    (law : B₀.chargeLaw) (cap : CapLift Z₀.action)
    (scalar : PointScalar F φ) (k : ScalarIdentity F one) (hn : C₀.normalizedUnit one)
    (invar : ∀ r, M₀.act r φ = φ) (tst : splitTests C₀ encode)
    (D : GradedLabels M₀ P₀ q encode)
    (cyclic : ((resolved P₀).build g₀ q.positive hookTests loc).HilbertCyclic)
    (hw : ‖w‖ = 1) (h₀ : w 0 = 0)
    (h : reflectedRays C₀ s.Ω φ w) :
    ∀ᶠ b : ℕ in atTop, ∀ z : Z, det z (perp z) = 1 →
      wilsonRepresents J b (wilsonN C₀ φ z w) (reflectedPair C₀ φ b w z) := by
  have pair (z : Z) (hz : det z (perp z) = 1)
      (hx : reflectedExpansion C₀ s.Ω true (wilsonN C₀ φ z w)) :=
    wilson_represent q same tst loc cyclic D
      (wilson_limits q same loc M₀ tens law cap scalar k hn invar tst D hz hw h₀).1 hx
  filter_upwards [pair (1,0) (by simp [det,perp]) h.1,
    pair (0,1) (by simp [det,perp]) h.2] with b h₁ h₂
  intro z hz t ht d hd
  rw [reflectedPair,wilson_pair_field,map_add,map_smul,map_smul,h₁ t ht d hd,h₂ t ht d hd]
  exact (wilson_columns q same loc M₀ tens law cap scalar k hn invar tst D hz hw h₀ t d hd).symm

theorem wilson_even (same : q.physical = Z₀.fields.susy)
    (loc : (resolved P₀).Local g₀ q.positive hookTests)
    (M₀ : SpinMultiplet C₀ B₀ R₀) (tens : M₀.tensorFields)
    (law : B₀.chargeLaw) (cap : CapLift Z₀.action)
    (scalar : PointScalar F φ) (k : ScalarIdentity F one) (hn : C₀.normalizedUnit one)
    (invar : ∀ r, M₀.act r φ = φ) (tst : splitTests C₀ encode)
    (D : GradedLabels M₀ P₀ q encode)
    (cyclic : ((resolved P₀).build g₀ q.positive hookTests loc).HilbertCyclic)
    (hz : det z₀ (perp z₀) = 1) (hw : ‖w‖ = 1) (h₀ : w 0 = 0)
    (h : reflectedExpansion C₀ s.Ω false (wilsonM C₀ R₀ φ z₀ w)) :
    ∀ᶠ b : ℕ in atTop, wilsonRepresents J b (wilsonM C₀ R₀ φ z₀ w)
      (wilsonRepresentative J b (wilsonM C₀ R₀ φ z₀ w)) :=
  wilson_represent q same tst loc cyclic D
    (wilson_limits q same loc M₀ tens law cap scalar k hn invar tst D hz hw h₀).2.1 h

#print axioms XuGap.EnergyUnits.wilson_represent
#print axioms XuGap.EnergyUnits.wilson_rays
#print axioms XuGap.EnergyUnits.wilson_even

end EnergyUnits
end XuGap
