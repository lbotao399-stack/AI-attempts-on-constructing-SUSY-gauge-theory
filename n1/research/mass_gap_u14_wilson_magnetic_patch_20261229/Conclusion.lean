import WilsonPatch.Comparison
import WilsonPatch.Quadratic
import WilsonPatch.SectorLimit
import WilsonPatch.Original
import WilsonPatch.ThermalWindow
import WilsonPatch.PressureLimit

/-!
# A positive-measure finite-index patch and original microscopic integrals
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)

variable {n : ℕ} [NeZero n] {A : Config n} {r : Reference}

def probe (p : PatchChoice) (A : Config n) :=
  normalized A (gridProbe n 0 (3^p.j)) (gridProbe n Real.pi (3^p.j))

theorem canonical (h : Ready r n) (q : A ∈ pool r n) :
    determinantFloor r.p n ≤ volumeRead A ∧ 1/32 ≤ probe r.p A ∧
      ∀ t, doubleRead (3^r.p.j) t A = t^2 * (volumeRead A * probe r.p A) := by
  let d := fineBand (gauge_on_pool r (le_refl 0) h q).2 r.p.p.le (r.p.loops n A q)
  obtain ⟨_,_,_,_,_,_,pair,_⟩ := native_pair r.p.s h.start d q
  obtain ⟨u,hu,v,hv,eu,ev,pu,pv,b,x,y,_⟩ := pair
  have f : Frame (missing d.F) u v := ⟨hu,hv,eu,ev,pu,pv⟩
  have j := fine_data (gauge_on_pool r (le_refl 0) h q).2 r.p.p.le (r.p.loops n A q)
  obtain ⟨p,t⟩ := frame_identity (d:=d) r.p.s h.start q r.p.hc r.p.small j.2.1 j.2.2 f
  have a : volumeRead A ≠ 0 := ((det_pos r.p n).trans_le p).ne'
  have e : probe r.p A = b := by
    rw [probe,t (gridProbe n 0 (3^r.p.j)) (gridProbe n Real.pi (3^r.p.j))
      (fun _ => (profile_unit _).1) (fun _ => (profile_unit _).1),
      read,x,Complex.norm_real,Real.norm_of_nonneg (by linarith only [y] : 0 ≤ b)]
  refine ⟨p,y.trans_eq e.symm,fun t => ?_⟩
  rw [mass_factor,probe,normalized,mul_div_cancel₀ _ a]
  rfl

theorem patch_theorem :
    ∃ r : Reference, ∀ W : ℝ, ∃ L : ℕ, ∀ i l : ℕ, L ≤ l →
      ∀ (n : ℕ) [NeZero n], n = 32*3^i*3^l →
      0 < volume n ∧ volume n ≤ (linkMeasure n).real (pool r n) ∧
      ∀ A ∈ pool r n, Index r.p A ∧
        (∀ β : ℝ, 0 ≤ β → baseFloor r.c β r.D n ≤ twistedGauge β A) ∧
        0 < volumeRead A ∧ 1/32 ≤ probe r.p A ∧ emptyRead A = 0 ∧
        (∀ t, doubleRead (3^r.p.j) t A = t^2 * (volumeRead A * probe r.p A)) ∧
        ∀ k, ∀ G : Matrix (FullIndex n) (FullIndex n) ℂ, Stationary G W →
          Witness r.p.s r.p.c k (3^r.p.j) A G (terminalGraph k A G) := by
  obtain ⟨r⟩ := reference_exists
  refine ⟨r,fun W => ?_⟩
  obtain ⟨L,t⟩ := simultaneous r W
  refine ⟨L,?_⟩
  intro i l b n _ e
  obtain ⟨h,v,f⟩ := t i l b n e
  refine ⟨volume_pos _,v,fun A q => ?_⟩
  obtain ⟨d,p,u⟩ := canonical h q
  have g := (gauge_on_pool r (le_refl 0) h q).2
  have z := (marked_point h.even g h.start q).2.2.1
  exact ⟨(f A q).1,fun _ a => (gauge_on_pool r a h q).1,(det_pos _ _).trans_le d,p,z,u,
    (f A q).2⟩

theorem microscopic (r : Reference) :
    ∃ L : ℕ, ∀ {S : MagneticScales}, 4 ∣ S.n → ∀ b : Micro S, L ≤ b.k*b.N →
      Original r b := by
  obtain ⟨L,h⟩ := microscopic_after r
  exact ⟨L,fun t b g => original r b (h t b g)⟩

#print axioms XuGap.MagneticGrid.WilsonPatch.probe
#print axioms XuGap.MagneticGrid.WilsonPatch.canonical
#print axioms XuGap.MagneticGrid.WilsonPatch.patch_theorem
#print axioms XuGap.MagneticGrid.WilsonPatch.microscopic

end XuGap.MagneticGrid.WilsonPatch
