import Recovered.Strip
import Recovered.Translate

/-! Only the difference of the two residual logarithms enters. They can have an arbitrary common offset. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}
variable {t : Scale p S d a r J D e W} {z : Table d S.n a}
variable {q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)}
variable {h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}
open XuGap.NativePTransitions947 (Mat)
open scoped Matrix.L2OpNorm
variable {G B β : ℝ}
variable {g : Law p.s S d} {k : ℕ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {L : Micro S} {δ η : ℝ}
variable {Y : Readings t z g k} {T : Chain L.side S.n}
variable {ρ σ θ : ℝ}
variable {x₀ : Sight p} {ε : ℝ} {f₁ f₂ : C(UnitBox,ℝ)}
variable {Z : Motion d S.n a} {w : Config S.n → ℝ} {C : ℝ}
def logField (Z : Motion d S.n a) (β : ℝ) (w : Config S.n → ℝ) (U : Config S.n) :=
  gaugeLog S.n β U + w U - (Z.scalar.action U).re

def toll (p : PatchChoice) (S : MagneticScales) (d : Caps) (β C : ℝ) :=
  C + (3*β*radius p.s^2 - 6*(S.n:ℝ)^4*Real.log capPrice) +
    d.scalar*(markPrice p.s^2 + 4^2)

theorem toll_bound (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    (Z : Motion d S.n a) (pβ : 0 ≤ β) (u : U ∈ region p S) (v : V ∈ ball S)
    (o : w V ≤ w U + C) :
    logField (S:=S) Z β w V ≤ logField (S:=S) Z β w U + toll p S d β C := by
  have g := (protected_gauge pβ (magnetic_chords s.collar u)).2.1
  have h := (protected_gauge pβ (flat_chords s.collar v)).2.2
  have f := ((moving_columns s Z 0).1 U u).2.2.1
  have e := ((moving_columns s Z 0).2 V v).2.2.1
  have j : (Z.scalar.action U).re ≤ d.scalar*markPrice p.s^2 :=
    (Complex.re_le_norm _).trans f
  have k : -(d.scalar*4^2) ≤ (Z.scalar.action V).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans e)).1
  unfold logField toll
  linarith only [o,j,k,g,h]

theorem common_shift (Z : Motion d S.n a) (β : ℝ) (w : Config S.n → ℝ) (u : ℝ)
    (U V : Config S.n) :
    logField (S:=S) Z β (fun A => w A+u) V - logField (S:=S) Z β (fun A => w A+u) U =
      logField (S:=S) Z β w V - logField (S:=S) Z β w U := by
  unfold logField
  ring

#print axioms XuGap.MagneticGrid.Recovered.logField
#print axioms XuGap.MagneticGrid.Recovered.toll
#print axioms XuGap.MagneticGrid.Recovered.toll_bound
#print axioms XuGap.MagneticGrid.Recovered.common_shift

end XuGap.MagneticGrid.Recovered
end
