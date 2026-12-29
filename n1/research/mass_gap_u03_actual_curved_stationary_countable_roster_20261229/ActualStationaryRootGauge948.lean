import XuGap.ActualStationaryRootPath948

/-! Original gauge-leading curvature read at a single rooted row.
One fixed root-to-site path selection is applied to the whole row,
not chosen independently for terms after taking cancellations. -/
noncomputable section
namespace XuGap.ActualStationaryRootGauge948
open XuGap.NativePTransitions947 XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open XuGap.ActualStationaryPathForceJets948 XuGap.ActualStationaryRootPath948
open XuGap.ActualStationaryAxialEvaluation948

def gaugeParameter (A:LinkLog) (root:Site) (P:Site→List Step) (x:Site):Mat :=
  (actualLogs A root (P x)).sum

def loopRoute (P:Site→List Step) (x:Site) (s:Step):List Step :=
  P x++[s]++reversePath (P (x+stepVector s))

theorem rooted_gauge_read (A:LinkLog) (root:Site) (P:Site→List Step)
    (hP:∀ x,root+displacement stepVector (P x)=x) (x:Site) (s:Step) :
    (actualLogs A root (loopRoute P x s)).sum =
      signedLog A x s+gaugeParameter A root P x-gaugeParameter A root P (x+stepVector s) := by
  unfold loopRoute gaugeParameter
  have hx : root+displacement stepVector (P x++[s])=x+stepVector s := by
    rw [disp_append,←add_assoc,hP]
    simp [displacement]
  have hrev:=logs_reverse A root (P (x+stepVector s))
  rw [hP] at hrev
  rw [logs_append,logs_append,hP,hx,hrev]
  simp [actualLogs,occurrences]
  abel

theorem rooted_loop_end (root:Site) (P:Site→List Step)
    (hP:∀ x,root+displacement stepVector (P x)=x) (x:Site) (s:Step) :
    displacement stepVector (loopRoute P x s)=0 := by
  unfold loopRoute
  rw [disp_append,disp_append,disp_reverse]
  have he : displacement stepVector [s]=stepVector s := by simp [displacement]
  rw [he]
  have h:=hP x
  have h':=hP (x+stepVector s)
  have hq : displacement stepVector (P (x+stepVector s))=displacement stepVector (P x)+stepVector s := by
    apply add_left_cancel (a:=root)
    rw [h',←add_assoc,h]
  rw [hq]
  abel

theorem rooted_gauge_curvature (root:Site) (P:Site→List Step)
    (hP:∀ x,root+displacement stepVector (P x)=x) (x:Site) (s:Step) :
    ∃ c : List ActualStationaryAxialChain948.Corner,
      (∀ A:LinkLog,signedLog A x s+gaugeParameter A root P x-gaugeParameter A root P (x+stepVector s)
        =(c.map (loopLinear A)).sum) ∧
      c.length≤(loopRoute P x s).length^2 ∧
      (∀ u∈c,ActualStationaryAxialChain948.reachable root u.site (loopRoute P x s).length) := by
  have h:=rooted_loop_end root P hP x s
  have he:displacement stepVector (loopRoute P x s)=displacement stepVector ([]:List Step) := by simpa [displacement] using h
  obtain ⟨c,hc,hl,hs⟩:=exact_axial_roster root (loopRoute P x s) [] he
  refine ⟨c,?_,by simpa using hl,by simpa using hs⟩
  intro A
  rw [←rooted_gauge_read A root P hP x s]
  simpa [actualLogs,occurrences] using hc A

end XuGap.ActualStationaryRootGauge948
end
#print axioms XuGap.ActualStationaryRootGauge948.rooted_gauge_read
#print axioms XuGap.ActualStationaryRootGauge948.rooted_loop_end
#print axioms XuGap.ActualStationaryRootGauge948.rooted_gauge_curvature
