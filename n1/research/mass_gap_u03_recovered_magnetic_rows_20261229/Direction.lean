import Recovered.Lower

/-! Fix one ordered terminal frame and one measured four-column direction using only the original geometry. -/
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

structure Direction (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)) (k : ℕ) where
  left : Fields S.n
  right : Fields S.n
  axes : PairedRead (pairBand t z q k).F left right
  measured : ∀ y : ℂ, ‖y‖ ≤ 1/64 →
    1/64 ≤ (bracket (S:=S) left right (3^p.j) + y).re

theorem frame_volume (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)) (k : ℕ) :
    let f := pairFrame t z q k
    Nonempty (Direction t z q k) ∧ f.T.D.det = (f.T.D.det.re:ℂ) ∧
      S.reduced ≤ f.T.D.det.re := by
  intro f
  obtain ⟨⟨u,hu,v,hv,x,y,w,o,s,h,_,b⟩,l,j⟩ :=
    ordered_volume p.s t.pair.terminal.timed q S.hc t.pair.terminal.small f.T f.order
  have i : bracket (S:=S) u v (3^p.j) = (s:ℂ) := h
  exact ⟨⟨⟨u,v,⟨hu,hv,x,y,w,o⟩,by rw [i]; exact b⟩⟩,l,j⟩

def selected (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)) (k : ℕ) :
    Direction t z q k := Classical.choice (frame_volume t z q k).1

theorem frame_product (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)) (k : ℕ)
    (i : Direction t z q k) {y : ℂ} (b : ‖y‖ ≤ 1/64) :
    S.reduced * (1/64) ≤ ((pairFrame t z q k).T.D.det *
      (bracket (S:=S) i.left i.right (3^p.j) + y)).re := by
  have f := (frame_volume t z q k).2
  rw [f.1,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul f.2 (i.measured y b) (by norm_num) (S.reduced_pos.le.trans f.2)

#print axioms XuGap.MagneticGrid.Recovered.Direction
#print axioms XuGap.MagneticGrid.Recovered.frame_volume
#print axioms XuGap.MagneticGrid.Recovered.selected
#print axioms XuGap.MagneticGrid.Recovered.frame_product

end XuGap.MagneticGrid.Recovered
end
