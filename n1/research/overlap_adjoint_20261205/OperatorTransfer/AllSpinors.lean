import LocalBounds.Gradient

/-!
# Every nonzero spinor occurs on a finite covered atlas

The time covector belongs to every frame patch. Insert one chart
there, keep the previous cover and split the fixed shell on the chart.
-/
noncomputable section
open Set Topology
namespace XuGap
namespace EnergyUnits
open UniformGradient

theorem time_patch (F : Frame) : axis 0 ∈ F.patch := by
  have h {x y : Z} (h : det x y ≠ 0) : ray y (axis 0) ≠ 0 := by
    have hy : y ≠ 0 := by intro e; apply h; simp [e,det]
    intro e
    have a := future hy
    simp [direction,e] at a
  have hn : det F.y F.x ≠ 0 := by
    rw [show det F.y F.x = -det F.x F.y by unfold det; ring]
    exact neg_ne_zero.mpr F.basis
  have ha := F.distinct (one_ne_zero : (1:ℂ) ≠ 0)
  rw [one_smul] at ha
  have hb := F.distinct Complex.I_ne_zero
  exact ⟨h hn,h F.basis,h ha.2.1,h ha.2.2.1,h hb.2.1,h hb.2.2.1⟩

theorem chart_for_frame (F : Frame) : ∃ (I : Finset Chart), Covered I ∧
    ∃ c ∈ I, c.frame = F := by
  classical
  obtain ⟨r,hr,hs⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (F.open_patch.mem_nhds (time_patch F))
  let b : ContDiffBump (axis 0) := ⟨r/2,r,by linarith,by linarith⟩
  let c : Chart := ⟨F,axis 0,b,b.tsupport_eq.subset.trans hs⟩
  obtain ⟨I,hI⟩ := finite_atlas
  refine ⟨insert c I,?_,c,Finset.mem_insert_self _ _,rfl⟩
  intro k hk
  obtain ⟨d,hd,ha⟩ := mem_iUnion₂.mp (hI hk)
  exact mem_iUnion₂.mpr ⟨d,Finset.mem_insert_of_mem hd,ha⟩

theorem probe_for_spinor {x : Z} (hx : x ≠ 0) :
    ∃ I, Covered I ∧ ∃ p : Probe I, p.z = x := by
  obtain ⟨a⟩ := meridian x 1 1
  obtain ⟨b⟩ := meridian x 1 Complex.I
  rw [one_smul] at a b
  let F : Frame := ⟨x,perp x,det_perp hx,a,b⟩
  obtain ⟨I,hI,c,hc,eq⟩ := chart_for_frame F
  obtain ⟨f,_,_,hf,_⟩ := c.split shell
  refine ⟨I,hI,⟨c,hc,c.frame.realLine.w,c.frame.x,Or.inl ⟨rfl,Or.inl rfl⟩,f,hf⟩,?_⟩
  change c.frame.x = x
  rw [eq]

#print axioms XuGap.EnergyUnits.time_patch
#print axioms XuGap.EnergyUnits.chart_for_frame
#print axioms XuGap.EnergyUnits.probe_for_spinor
end EnergyUnits
end XuGap
