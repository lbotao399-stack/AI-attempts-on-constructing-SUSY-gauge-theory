import LocalBounds.WindowControl
/-!
# The correction vector in the original order of the eight products

The statement uses an arbitrary algebra and a linear observation to
separate the finite slot calculation from analysis on the Hilbert space.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000



variable {A B : Type} [Ring A] [Algebra ℂ A] [AddCommGroup B] [Module ℂ B]
    {Q P T : A} (L : A →ₗ[ℂ] B) (X Y : SeparatedSite Q P T)

def Compose.leftSlot (c : ℂ) : Fin 8 → A :=
  ![X.b,(X.center c).s,X.e,X.a,X.a,(X.center c).s,X.e,(X.center c).s]

def Compose.rightSlot (c : ℂ) : Fin 8 → A :=
  ![(Y.center c).s,Y.b,Y.a,Y.e,(Y.center c).s,Y.a,(Y.center c).s,Y.e]

def Compose.correctionSlot : Fin 8 → B :=
  ![L X.b,L Y.b,0,0,L X.a,L Y.a,L X.e,L Y.e]

theorem Compose.restore_slots (c : ℂ) (i : Fin 8) :
    L (leftSlot X 0 i * rightSlot Y 0 i) =
      L (leftSlot X c i * rightSlot Y c i) + c • correctionSlot L X Y i := by
  fin_cases i
  · exact restore_second L Y c X.b
  · exact restore_first L X c Y.b
  · change L (X.e * Y.a) = L (X.e * Y.a) + c • (0 : B)
    rw [smul_zero,add_zero]
  · change L (X.a * Y.e) = L (X.a * Y.e) + c • (0 : B)
    rw [smul_zero,add_zero]
  · exact restore_second L Y c X.a
  · exact restore_first L X c Y.a
  · exact restore_second L Y c X.e
  · exact restore_first L X c Y.e

theorem Compose.check_eight (p : Fin 8 → Prop)
    (a : p 0) (b : p 1) (c : p 2) (d : p 3) (e : p 4) (f : p 5) (g : p 6) (h : p 7) :
    ∀ i, p i := by
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  · exact g
  · exact h

#print axioms XuGap.Compose.restore_slots
#print axioms XuGap.Compose.check_eight
end XuGap
