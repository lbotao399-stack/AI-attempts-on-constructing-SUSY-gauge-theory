import XuGap.MagneticPhysicalSeam947
import XuGap.MagneticCoverDescent947
namespace XuGap.MagneticCoverCov947
noncomputable section
open XuGap.MagneticSpin947 XuGap.MagneticGammaHermitian947
open XuGap.MagneticMixedDerivatives947 XuGap.MagneticDiracAnticommutator947
open XuGap.MagneticCrossSeam947 XuGap.MagneticPhysicalSeam947 XuGap.MagneticCoverDescent947

def isY (k:Fin 4):Prop := k=1 ∨ k=3

theorem cov_periodic_y (m n:ℕ) (i k:Fin 4) (hk:isY k) (f:MagCoord→Spin)
    (hf:Differentiable ℝ f) (hs:∀ x,f (x+e k)=f x) (x:MagCoord) :
    cov (magneticC m n) i f (x+e k)=cov (magneticC m n) i f x := by
  have hc (x:MagCoord) : magneticC m n i (x+e k)=magneticC m n i x := by
    rcases hk with rfl|rfl <;> fin_cases i <;> simp [magneticC,e,Pi.single_apply]
  have h := cov_cross_seam m n f (fun _=>1) i k hf (fun x=>by rw [hs,one_smul])
    (fun _ _=>rfl) hc x
  simpa only [one_smul] using h

theorem partial_periodic_y (i k:Fin 4) (f:MagCoord→Spin)
    (hf:Differentiable ℝ f) (hs:∀ x,f (x+e k)=f x) (x:MagCoord) :
    pD i f (x+e k)=pD i f x := by
  have h := partial_cross_seam f (fun _=>1) i k hf (fun x=>by rw [hs,one_smul]) (fun _ _=>rfl) x
  simpa only [one_smul] using h

theorem D_periodic_y (m n:ℕ) (i j k:Fin 4) (hk:isY k)
    (f:MagCoord→Spin) (hf:Differentiable ℝ f) (hs:∀ x,f (x+e k)=f x) (x:MagCoord) :
    D m n i j f (x+e k)=D m n i j f x := by
  unfold D
  rw [cov_periodic_y m n i k hk f hf hs,cov_periodic_y m n j k hk f hf hs]

theorem D_contDiff_one (m n:ℕ) (i j:Fin 4) (f:MagCoord→Spin) (hf:ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (D m n i j f) := by
  have hi := ((gammaCLM i).restrictScalars ℝ).contDiff.comp (cov_C1 m n i f hf)
  have hj := ((gammaCLM j).restrictScalars ℝ).contDiff.comp (cov_C1 m n j f hf)
  exact hi.add hj

/-- Original fiber line along an actual Euclidean coordinate with a
variable anchor t. Used to obtain the genuine rectangle derivative. -/
theorem line_deriv_at (f:MagCoord→Spin) (x:MagCoord) (i:Fin 4)
    (hf:Differentiable ℝ f) (t:ℝ) :
    HasDerivAt (fun s:ℝ=>f (x+s • e i)) (pD i f (x+t • e i)) t := by
  have hline : HasDerivAt (fun s:ℝ=>x+s • e i) (e i) t := by
    simpa only [one_smul] using ((hasDerivAt_id t).smul_const (e i)).const_add x
  exact (hf (x+t • e i)).hasFDerivAt.comp_hasDerivAt t hline

/-- Derivative of a genuine descended physical cover along each
rectangle coordinate's real chart, including the circle lifts. -/
theorem descended_line_deriv (f:MagCoord→Spin) (x:MagCoord) (i:Fin 4)
    (hf:Differentiable ℝ f) (h1:∀ x,f (x+e 1)=f x) (h3:∀ x,f (x+e 3)=f x) (t:ℝ) :
    HasDerivAt (fun s:ℝ=>descend f (chart (x+s • e i)))
      (pD i f (x+t • e i)) t := by
  simp_rw [descend_chart f h1 h3]
  exact line_deriv_at f x i hf t

end
end XuGap.MagneticCoverCov947
#print axioms XuGap.MagneticCoverCov947.cov_periodic_y
#print axioms XuGap.MagneticCoverCov947.partial_periodic_y
#print axioms XuGap.MagneticCoverCov947.D_periodic_y
#print axioms XuGap.MagneticCoverCov947.D_contDiff_one
#print axioms XuGap.MagneticCoverCov947.line_deriv_at
#print axioms XuGap.MagneticCoverCov947.descended_line_deriv
