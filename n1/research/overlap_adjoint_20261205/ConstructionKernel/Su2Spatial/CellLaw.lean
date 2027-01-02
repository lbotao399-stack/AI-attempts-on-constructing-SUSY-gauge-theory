import Su2Spatial.Iterated

/-! The time reflection about the plane between zero and one shifts a spatial link by one time step. A temporal link also reverses orientation. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

theorem cellCylinder.mono (h : cellCylinder d c) (hd : d ≤ b) : cellCylinder b c :=
  ⟨h.1.mono hd,fun r s hr hs U V e => h.2 r s (hr.mono hd) (hs.mono hd) U V
    (fun x hx j => e x (hx.mono hd) j)⟩

theorem cellCylinder.mul (ha : cellCylinder b a) (hc : cellCylinder b c) : cellCylinder b (a*c) := by
  refine ⟨ha.1.mul hc.1,?_⟩
  intro r s hr hs U V e
  simp only [Pi.mul_apply,ha.2 r s hr hs U V e,hc.2 r s hr hs U V e]

theorem cellCylinder.constant (z : ℂ) : cellCylinder b (fun _ _ => z) :=
  ⟨cylinder.constant z,fun _ _ _ _ _ _ _ => rfl⟩

theorem cellCylinder.translate {y : CoverSite} (h : cellCylinder b a) (hy : inCell d y) :
    cellCylinder (b+d) (fun r U => a r ((Torus.translate y).cfg U)) := by
  refine ⟨h.1.translate hy.cube,?_⟩
  intro r s hr hs U V e
  apply h.2 r s (hr.mono (by omega)) (hs.mono (by omega))
  intro x hx j
  simp only [Move.cfg,project_translate]
  exact e _ (hx.add hy) j

theorem cellCylinder.reflected (h : cellCylinder b c) :
    cellCylinder (b+1) (fun r U => star (c r (reflectedLinks U))) := by
  refine ⟨h.1.reflected.mono (by omega),?_⟩
  intro r s hr hs U V e
  apply congrArg star
  apply h.2 r s (hr.mono (by omega)) (hs.mono (by omega))
  intro x hx j
  rw [reflected_links_read,reflected_links_read,← project_reverse,← project_reverse,
    ← project_advance,← project_advance]
  split
  · rw [e _ (hx.reverse.mono (by omega)) 3]
  · exact e _ (hx.reverse.add (inCell.step 3)) j

theorem cell_contact {n l : Shape} (hn : surrounds b n) (hl : surrounds b l)
    (i j : CoverSlot) (hi : inCell b i.1) (hj : inCell b j.1) :
    contactForm n (boxRow n i) (boxRow n j) = contactForm l (boxRow l i) (boxRow l j) := by
  have he (s : Shape) (hs : surrounds b s) :
      projectSite s i.1 = projectSite s j.1 ↔ i.1 = j.1 :=
    ⟨hs.injective hi hj,congrArg _⟩
  simp only [boxRow_single,map_smul,LinearMap.smul_apply,contact_site,projectSlot,
    he n hn,he l hl,smul_smul]
  split
  · rename_i h
    rw [h.1,sign_sq,sign_sq]
  · simp

theorem cellCylinder.contact (i j : CoverSlot) (hi : inCell b i.1) (hj : inCell b j.1) :
    cellCylinder b (fun r _ => contactForm r.geometry.n (boxRow r.geometry.n i)
      (boxRow r.geometry.n j)) :=
  ⟨(boxVector.basis _ hi.cube).contact (boxVector.basis _ hj.cube),
    fun _ _ hr hs _ _ _ => cell_contact hr hs i j hi hj⟩

end Thermal.Su2Construction
end
