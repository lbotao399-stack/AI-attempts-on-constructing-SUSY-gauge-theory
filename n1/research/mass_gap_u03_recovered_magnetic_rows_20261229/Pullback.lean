import Recovered.Translate
import Recovered.Kernel

/-! A lower bound for the translated vacuum from the last bond and the exact fine integral. -/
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
variable {m : ℕ} {l : ℝ}
def pulled (p : PatchChoice) (T : Chain L.side S.n) (U : Config S.n) :=
  atTerminal T L.vac (flatMove p S U)

theorem pulled_int (p : PatchChoice) (T : Chain L.side S.n) :
    Integrable (pulled p T (L:=L)) (linkMeasure S.n) :=
  ((flat_law p S).integrable_comp (terminal_integrable T L.vac).aestronglyMeasurable).mpr
    (terminal_integrable T L.vac)

def visits (p : PatchChoice) (L : Micro S) (T : Chain L.side S.n) (l : ℝ) : Prop :=
  ∀ᵐ U ∂linkMeasure S.n, U ∈ region p S →
    L.vac.compensated * l ≤ pulled (L:=L) p T U

theorem last_visit (p : PatchChoice) (L : Micro S) (T : Chain L.side m)
    {v : Bond m S.n} (h : lowerOn v (ball S) l) :
    visits p L (T.step v) l := by
  have e := (flat_law p S).quasiMeasurePreserving.ae (last_floor T h L.vac)
  filter_upwards [e] with U t
  exact fun q => t (flat_move q)

#print axioms XuGap.MagneticGrid.Recovered.pulled
#print axioms XuGap.MagneticGrid.Recovered.pulled_int
#print axioms XuGap.MagneticGrid.Recovered.visits
#print axioms XuGap.MagneticGrid.Recovered.last_visit

end XuGap.MagneticGrid.Recovered
end
