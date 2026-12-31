import PairedWords.BothReadings
import PairedWords.Express

/-! Every such finite physical polynomial gives a legal comparison insertion. Its coefficients are bounded by compactness of the link domain. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory TwistedVacuum
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1WilsonFrameU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {n : ℕ} [NeZero n] {a : Fin 4} (h : EvenBox n)
variable {J K : Type} [Fintype J] [Fintype K] {B C : Config n → Obs n}

def GaugeInvariant (B : Config n → Obs n) : Prop :=
  ∀ g U, B (gauge ∅ g U) = changeSlots g (B U)

theorem basis_admitted (b : Bool) (P : Basis n a J) (hg : GaugeInvariant (P.value h)) :
    Supported b P.asObs := by
  refine ⟨P.inside,fun j => ⟨(P.cont j).measurable,?_⟩,?_⟩
  · obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (P.cont j).continuousOn
    exact ⟨C,fun U => hC U (Set.mem_univ _)⟩
  · intro F _ g U
    rw [basis_low h,basis_low h,roll_gauge,hg]
    have p (X : Obs n) :
        rollAlg h a (changeSlots (g ∘ roll h a) X) = changeSlots g (rollAlg h a X) :=
      DFunLike.congr_fun (roll_change h a g) X
    rw [p]
    exact DFunLike.congr_fun (read_frame g F b) _

structure Physical (a : Fin 4) (B : Config n → Obs n) : Prop where
  good : B ∈ Good n
  sites : ∀ U, B U ∈ localized (upper a)
  links : ∀ U V, OnLinks (upper a) U V → B U = B V
  gauge : GaugeInvariant B

theorem assemble (hb : Physical a B) (b : Bool) :
    ∃ (J : Type) (_ : Fintype J) (O : Observable n a J), Supported b O ∧
    ∀ (F : Fermions (Slot n) (Carrier (Slot n))) (U : Config n),
      upWord h F b O U = readObs F b (B U) ∧
      downWord h F b O U = readObs F b (linkStar a (B (mirror a U))) := by
  obtain ⟨J,_,P,hP⟩ := express h hb.good hb.sites hb.links
  have eq : P.value h = B := funext hP
  refine ⟨J,inferInstance,P.asObs,basis_admitted h b P (eq.symm ▸ hb.gauge),fun F U => ?_⟩
  rw [basis_up,basis_down,hP,hP]
  exact ⟨rfl,rfl⟩

#print axioms PairedWords.GaugeInvariant
#print axioms PairedWords.basis_admitted
#print axioms PairedWords.Physical
#print axioms PairedWords.assemble

end PairedWords
end
