import SeaFrames.Accessible

/-! The reverse inclusion uses the signed odd part of the joint test. For invariant records this gives equality of the entire attainable sets, before taking a modulus. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (a b : Fin 3)
variable {Y : Type*} [mY : MeasurableSpace Y] {R : Field s × ℝ → Y}
variable {t : Label s.reference.geometry.n}

include hs in
theorem exact_set (hne : x ≠ y) (hf : Controlled s f A) (hw : Controlled s w B)
    (fi : Rooted (x,a) f) (wi : Rooted (x,a) w)
    (hi : tone t (x,a) = -1) (hj : tone t (y,b) = 1)
    (hr : Measurable R) (hr' : ∀ P, R (shiftPoint (twist t) P) = R P) :
    outcomes s f (pairedFamily s (reroot p a b w)) (withSign p a b R) =
      outcomes s f (pairedFamily s w) R := by
  refine Set.Subset.antisymm ?_ (attainable hs p a b hne f w R)
  rintro z ⟨q,hq,hb,rfl⟩
  obtain ⟨u,v,hu,hv,bu,bv,e⟩ := split_test (tag_range p a b) hq hb
  refine ⟨v,hv,bv,?_⟩
  have he := fixed_zero hs fi (new_root p a b wi) hi hj
    (q:=u) (funext fun P => constant_on_fibers hu (hr' P))
  have hm : Measurable (fun P => signTag p a b P * v P) :=
    (tag_meas p a b).mul (hv.mono hr.comap_le le_rfl)
  have bs : ∀ P, ‖signTag p a b P * v P‖ ≤ 1 := fun P => by
    rw [norm_mul, tag_norm, one_mul]
    exact bv P
  rw [funext e, value_sum hs hf (paired_control (controlled_root p a b hw))
    (hu.mono hr.comap_le le_rfl) hm bu bs, he, zero_add, switch_value hs p a b hne]

#print axioms XuGap.SeaFrames.exact_set

end XuGap.SeaFrames
