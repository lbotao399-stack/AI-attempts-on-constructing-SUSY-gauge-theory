import XuGap.OriginalU10AdmittedValidChart851
import XuGap.OriginalU10ValidPointDensity851
namespace XuGap.NativeSchwartz
noncomputable section
open Set MeasureTheory
open scoped ContDiff
variable {ι:Type} (i:ι)(x:Momentum)(r:ℝ)(hr:0<r)
/-- Explicit normalized smooth bump at the actual Euclidean point; its
support is certified by the literal time coordinate and no metadata fit. -/
def originalU10PointBump851:ContDiffBump x:=⟨r/2,r,by linarith,by linarith⟩
def originalU10PointBumpLabel851:OriginalU10PhysicalLabel851 ι where
  field:=i
  profile:=fun y=>(originalU10PointBump851 x r hr).normed volume y
  lo:=x 0-r
  hi:=x 0+r
theorem originalU10PointBump_admitted851:
    (originalU10PointBumpLabel851 i x r hr).admitted:=by
  let b:=originalU10PointBump851 x r hr
  refine ⟨?_,?_,?_⟩
  · intro y hy
    have hb:b.normed volume y≠0:=by
      intro hh;apply hy;simpa [originalU10PointBumpLabel851,b] using hh
    have hs:y∈Metric.ball x b.rOut:=by
      rw [←b.support_normed_eq (μ:=volume)]
      exact hb
    have hd:‖y-x‖<r:=by
      simpa [Metric.mem_ball,dist_eq_norm,b,originalU10PointBump851] using hs
    have hp:|y 0-x 0|≤‖y-x‖:=by
      simpa [PiLp.sub_apply,Real.norm_eq_abs] using (PiLp.norm_apply_le (y-x) 0)
    change x 0-r≤y 0∧y 0≤x 0+r
    have hq:=abs_lt.mp (hp.trans_lt hd)
    exact ⟨by linarith [hq.1],by linarith [hq.2]⟩
  · exact Complex.ofRealCLM.contDiff.comp (b.contDiff_normed (μ:=volume) (n:=⊤))
  · refine (b.hasCompactSupport_normed (μ:=volume)).of_isClosed_subset (isClosed_tsupport _) ?_
    apply closure_mono
    intro y hy
    change y ∈ Function.support (b.normed volume)
    intro hh
    exact hy (by simpa [originalU10PointBumpLabel851,b] using hh)
def originalU10AdmittedPointBump851:OriginalU10AdmittedLabel851 ι:=
  ⟨originalU10PointBumpLabel851 i x r hr,originalU10PointBump_admitted851 i x r hr⟩
variable (P:List (ι×Momentum))
include hr in
/-- A common sufficiently small radius gives one actual admitted
chronological word approximating the given ordered positive point
word. Pairwise time gaps and positivity are literal supports. -/
theorem originalU10PointBumpWord_valid851
    (h0:∀ p∈P,r<p.2 0)
    (hgap:P.Pairwise (fun p q=>p.2 0+2*r<q.2 0)):
    originalU10TimedValid851 (fun A:OriginalU10AdmittedLabel851 ι=>A.val.lo)
      (fun A=>A.val.hi) (P.map (fun p=>originalU10AdmittedPointBump851 p.1 p.2 r hr)):=by
  constructor
  · intro A hA
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hA
    change 0<p.2 0-r∧p.2 0-r≤p.2 0+r
    exact ⟨by linarith [h0 p hp],by linarith⟩
  · rw [List.pairwise_map]
    refine hgap.imp ?_
    intro p q hq
    change p.2 0+r<q.2 0-r
    linarith
#print axioms originalU10PointBump_admitted851
#print axioms originalU10PointBumpWord_valid851
end
end XuGap.NativeSchwartz
