import TwistedVacuum.Reads

/-! One crossing uses the identity. The other retains the magnetic action. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
variable {n : ℕ} [NeZero n]
variable {a μ ν : Fin 4} {x : Site n}


theorem cross_middle (hn : EvenBox n) (β : ℝ) (S : Axes) (U V : Config n) (e : ν ≠ a)
    (b : middle a x) : cell β S (paste a U V) x a ν = face β (U (x,ν)) (V (x,ν)) := by
  have bp : border a x := Or.inl b
  have h : low a x := by
    unfold low
    unfold middle at b
    omega
  have t : (coord x a).val + 1 ≠ n := by
    have := hn.size
    unfold middle at b
    omega
  have k : ¬ low a (advance x a) := by
    unfold low
    rw [forward_val,if_neg t]
    unfold middle at b
    omega
  unfold cell route
  rw [paste_border U V ((transverse_border x e).mpr bp),paste_border U V bp,
    paste_tangent U V _ x e,paste_tangent U V _ (advance x a) e,
    if_pos h,if_neg k, map_one,mul_one,one_mul,glue_plain t]
  have r : reflect a (advance x a) = x := back_border hn bp
  rw [r]
  rfl

theorem turn_pair (a : Fin 4) (β : ℝ) (u v : SU2) :
    face β v (turn a u) = face β u (turn a v) := by
  rw [face_symm, ← turn_face a,turn_twice]

theorem cross_last (hn : EvenBox n) (β : ℝ) (S : Axes) (U V : Config n) (e : ν ≠ a)
    (b : last a x) :
    cell β S (paste a U V) x a ν =
      face β (U (advance x a,ν)) (glue S x a (V (advance x a,ν))) := by
  have bp : border a x := Or.inr b
  have h : ¬ low a x := by
    have := hn.size
    unfold low
    unfold last at b
    omega
  have k : low a (advance x a) := by
    have := hn.size
    unfold low
    rw [forward_val,if_pos b]
    omega
  unfold cell route
  rw [paste_border U V ((transverse_border x e).mpr bp),paste_border U V bp,
    paste_tangent U V _ x e,paste_tangent U V _ (advance x a) e,
    if_neg h,if_pos k,map_one,mul_one,one_mul,reflect_at_plane hn bp]
  unfold glue
  split
  · exact turn_pair a β _ _
  · exact face_symm β _ _

#print axioms TwistedVacuum.cross_middle
#print axioms TwistedVacuum.turn_pair
#print axioms TwistedVacuum.cross_last

end TwistedVacuum
end
