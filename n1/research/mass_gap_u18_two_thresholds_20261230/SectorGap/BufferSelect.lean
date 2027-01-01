import SectorGap.BufferLower
import SectorGap.StripTransport
import SlopeSelection.Vacuum
import PhysicalSector.Prices

/-!
# A common cutoff from the slope argument

The seven estimates use the buffered interval. The conclusion holds
on the original cut [C,2C], also for subtractions chosen after the
cutoff and the periods. No upper estimate on the energy is used.
-/

noncomputable section
open Filter Set MeasureTheory LatticeGap LatticeDag LatticeDag.Energy
namespace SectorGap.BareRunning.Schedule
open ZeroGrid
variable {s : Schedule}

theorem extend_sign (L : Listing s.drive) (c : L.Count) (r : L.Relative)
    (t : Bands.Sign (Reached L) s.cost) :
    EnergyNonneg L.scalar.disk := by
  obtain ⟨B,o⟩ := descend L c r
  obtain ⟨n,cover⟩ := Bands.cover s.cost s.family.hi increment
  have b := t.more o n
  intro K ε he
  filter_upwards [b K ε he] with i q
  exact fun x hx u hu H z e up => q x H e ⟨hx,u,hu,z,up⟩ (hx.2.le.trans cover)

variable (L : Listing s.buffer.drive)

theorem seven (c : L.Count) (r : L.Relative) (l : L.Small 1)
    (w : StripTwist L) (t : Bands.Sign (Reached L) s.buffer.cost) :
    SlopeSelection.Seven L.scalar.disk 1 1 s.cost :=
  ⟨L.relative_iff.mp r,scalar_shift L c r,(strip_iff L c r).mp w,
    (PhysicalSector.small_iff (cap L r)).mpr ((L.small_iff 1).mp l),
    L.rate_iff.mp s.buffer.rate,s.buffered_shift,extend_sign L c r t⟩

theorem selected (c : L.Count) (r : L.Relative) (l : L.Small 1)
    (w : StripTwist L) (t : Bands.Sign (Reached L) s.buffer.cost) :
    ∃ (u : ℕ → ℕ) (hu : StrictMono u),
      ∀ᵐ x ∂volume.restrict (Energy.cut s.family s.cost_pos s.fits).I,
      ∃ (p : ℕ → ℕ) (hp : StrictMono p),
        Energy.Choice ((s.family.tr x).sub p u hp hu) ∧
        Subtraction.EveryLower s.family s.drive.R x p u hp hu := by
  obtain ⟨_,u,q,hu,hq,H,z,e,a⟩ :=
    SlopeSelection.lattice_limits s.buffer.lattices one_pos L.scalar.disk s.cost_pos s.room
      L.scalar.formulas (seven L c r l w t)
  have sub : (Energy.cut s.family s.cost_pos s.fits).I ⊆
      SlopeSelection.inner s.buffer.family s.cost := by
    refine Icc_subset_Icc le_rfl ?_
    change 2*s.cost ≤ 2*s.buffer.cost - s.cost
    rw [s.width]
    linarith [s.cost_pos]
  have top := Subtraction.ordinary L.scalar.formulas (cap L r) (L.count_iff.mp c)
  refine ⟨u,hu,?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub a,
    ae_restrict_mem measurableSet_Icc] with x ha hx
  obtain ⟨_,b,d,j,hj,B,g⟩ := ha
  obtain ⟨f,v⟩ := SlopeSelection.endpoints L.scalar.disk x (hq.comp hj) hu
    (H := H) (r := z) (e := e) (fun i => (b i).1) (d.comp hj.tendsto_atTop) g
  have hx' : x ∈ s.family.I :=
    ⟨(le_add_of_nonneg_right s.cost_pos.le).trans hx.1,hx.2⟩
  refine ⟨q ∘ j,hq.comp hj,f,fun T rad h => ?_⟩
  exact restrict_lower top.toUpper hx' v T (rad.le.trans s.inside_radius) h

end SectorGap.BareRunning.Schedule

#print axioms SectorGap.BareRunning.Schedule.extend_sign
#print axioms SectorGap.BareRunning.Schedule.seven
#print axioms SectorGap.BareRunning.Schedule.selected
