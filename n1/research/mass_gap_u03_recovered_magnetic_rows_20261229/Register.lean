import Recovered.Native

/-! Literal graph at a terminal lattice, retaining the complete signed reading. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot)
variable {n k : ℕ} [NeZero n] {a b r : ℝ} {s : Selection} {A : Config n}
open XuGap.ActualStationaryReflectedPair948 XuGap.ActualStationaryReflectedPairReality948
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualStationaryReflectedPositive948
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativeQuaternionicMatrix
open XuGap.ActualNativeSpectralProjection
open XuGap.ActualMagneticGraphProjector XuGap.ActualMagneticGraphClosure
variable {K : Op n} {M : Type} {E : Chart n M} {V : Data E A} {B W : ℝ}

variable {p : PatchChoice} {C : ℝ}

def registered (p : PatchChoice) (W : ℝ) (A : Config n) (k : ℕ) (K : Op n) : Prop :=
  Witness p.s p.c k (3^p.j) A (pushMatrix K) (physicalGraph k A K) ∧
    ∃ d : Band A (totalPrice p.D W), d.H = positive k A ∧
      d.C₀ = graphC (positive k A) K ∧ d.width = k ∧ d.F = physicalGraph k A K

theorem register (w : p.late W C n)
    (q : A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4))
    (u : Stationary (pushMatrix K) W) (k : ℕ) : registered p W A k K := by
  obtain ⟨x,y,z⟩ := terminal_equal (K:=K) k p.p.le (p.loops n A q) w.2.1
  have a := chosen_graph w q k u
  rw [z] at a
  exact ⟨a,sampledBand k p.p.le (p.loops n A q) w.2.1 u,x,y,rfl,
    (terminal_graph k p.p.le (p.loops n A q) w.2.1 u).symm.trans z⟩

theorem primitive_registration (w : p.late (uniformPrice p.s B) (markPrice p.s) n)
    (q : A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4))
    (h : V.realTerms) (b : capped V B) (k : ℕ) :
    registered p (uniformPrice p.s B) A k V.raw :=
  register w q (exactStationary h b q w.2.2) k

#print axioms XuGap.MagneticGrid.Recovered.registered
#print axioms XuGap.MagneticGrid.Recovered.register
#print axioms XuGap.MagneticGrid.Recovered.primitive_registration

end XuGap.MagneticGrid.Recovered
end
