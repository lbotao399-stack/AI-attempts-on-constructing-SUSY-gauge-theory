import Recovered.Register
import CellTerminal

/-! One late scale for all widths, initial fields and recovered coefficients. -/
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
variable {x y : CellSpace} {h g : C(UnitBox,ℝ)} {ε : ℝ}

def identifies (p : PatchChoice) (W : ℝ) (x y : CellSpace) (h g : C(UnitBox,ℝ))
    (ε : ℝ) (A : Config n) (k : ℕ) (K : Op n) : Prop :=
  let F := physicalGraph k A K
  registered p W A k K ∧
  ‖modeProjection F-limitingProjection p.s‖ ≤ readRate p.s (totalPrice p.D W)*(n:ℝ)⁻¹ ∧
    ∀ u v, PairedRead F u v → ‖modeRead h g u v-continuumPair h g x y‖ < ε

theorem uniform_registration (a : FixedLines p.s x y) (W C : ℝ)
    (h g : C(UnitBox,ℝ)) (e : 0 < ε) :
    ∃ L : ℕ, ∀ i l : ℕ, L ≤ l → ∀ n : ℕ, ∀ [NeZero n], n = 32*3^i*3^l →
      p.late W C n ∧ ∀ A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4), ∀ k : ℕ,
        ∀ K : Op n, Stationary (pushMatrix K) W → identifies p W x y h g ε A k K := by
  obtain ⟨L,t⟩ := terminal_read (p:=p) a W C h g e
  refine ⟨L,?_⟩
  intro i l j n _ side
  obtain ⟨w,d⟩ := t i l j n side
  refine ⟨w,?_⟩
  intro A q k K u
  have b := (d A q k _ u).2
  rw [(terminal_equal (K:=K) k p.p.le (p.loops n A q) w.2.1).2.2] at b
  exact ⟨register w q u k,b⟩

#print axioms XuGap.MagneticGrid.Recovered.identifies
#print axioms XuGap.MagneticGrid.Recovered.uniform_registration

end XuGap.MagneticGrid.Recovered
end
