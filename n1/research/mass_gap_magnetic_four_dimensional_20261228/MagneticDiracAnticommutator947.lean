import XuGap.MagneticMixedDerivatives947
import XuGap.MagneticGammaHermitian947
namespace XuGap.MagneticDiracAnticommutator947
noncomputable section
open XuGap.MagneticSpin947 XuGap.MagneticGammaHermitian947 XuGap.MagneticMixedDerivatives947

def D (m n:ℕ) (i j:Fin 4) (f:MagCoord→Spin) (x:MagCoord) : Spin :=
  gamma i (cov (magneticC m n) i f x)+gamma j (cov (magneticC m n) j f x)

theorem cov_add (m n:ℕ) (i:Fin 4) (f g:MagCoord→Spin)
    (x:MagCoord) (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) :
    cov (magneticC m n) i (fun y=>f y+g y) x =
      cov (magneticC m n) i f x+cov (magneticC m n) i g x := by
  unfold cov pD
  rw [fderiv_add hf hg]
  simp only [ContinuousLinearMap.add_apply,smul_add]
  abel

theorem cov_gamma (m n:ℕ) (i j:Fin 4) (f:MagCoord→Spin) (x:MagCoord)
    (hf:DifferentiableAt ℝ f x) :
    cov (magneticC m n) i (fun y=>gamma j (f y)) x =
      gamma j (cov (magneticC m n) i f x) := by
  let A : Spin→L[ℝ]Spin := (gammaCLM j).restrictScalars ℝ
  have he : (fun y=>gamma j (f y))=A ∘ f := rfl
  unfold cov pD
  rw [he,(A.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  change gamma j (fderiv ℝ f x (e i))+magneticC m n i x • gamma j (f x) =
    gamma j (fderiv ℝ f x (e i)+magneticC m n i x • f x)
  rw [gamma_add,gamma_smul]

theorem cov_C1 (m n:ℕ) (i:Fin 4) (f:MagCoord→Spin) (hf:ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (cov (magneticC m n) i f) := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (magneticC m n i) := (magneticC_contDiff m n i).of_le (by norm_num)
  have hb : IsBoundedBilinearMap ℝ (fun z : ℂ × Spin => z.1 • z.2) := isBoundedBilinearMap_smul
  have hs : ContDiff ℝ 1 (fun x=>magneticC m n i x • f x) := hb.contDiff.comp (h2.prodMk h1)
  exact (partial_contDiff i f hf).add hs

theorem gamma_cov_diff (m n:ℕ) (i:Fin 4) (f:MagCoord→Spin) (hf:ContDiff ℝ 2 f) (x:MagCoord) :
    DifferentiableAt ℝ (fun y=>gamma i (cov (magneticC m n) i f y)) x :=
  ((gammaCLM i).restrictScalars ℝ).differentiableAt.comp x
    ((cov_C1 m n i f hf).differentiable (by norm_num) x)

theorem D_cross_expansion (m n:ℕ) (i j k l:Fin 4)
    (f:MagCoord→Spin) (hf:ContDiff ℝ 2 f) (x:MagCoord) :
    D m n i j (D m n k l f) x =
      gamma i (gamma k (cov (magneticC m n) i (cov (magneticC m n) k f) x))+
      gamma i (gamma l (cov (magneticC m n) i (cov (magneticC m n) l f) x))+
      gamma j (gamma k (cov (magneticC m n) j (cov (magneticC m n) k f) x))+
      gamma j (gamma l (cov (magneticC m n) j (cov (magneticC m n) l f) x)) := by
  unfold D
  rw [cov_add m n i _ _ x (gamma_cov_diff m n k f hf x) (gamma_cov_diff m n l f hf x),
    cov_add m n j _ _ x (gamma_cov_diff m n k f hf x) (gamma_cov_diff m n l f hf x)]
  rw [cov_gamma m n i k _ x ((cov_C1 m n k f hf).differentiable (by norm_num) x),
    cov_gamma m n i l _ x ((cov_C1 m n l f hf).differentiable (by norm_num) x),
    cov_gamma m n j k _ x ((cov_C1 m n k f hf).differentiable (by norm_num) x),
    cov_gamma m n j l _ x ((cov_C1 m n l f hf).differentiable (by norm_num) x)]
  simp only [gamma_add]
  abel

private theorem cross02 (v:Spin) : gamma 0 (gamma 2 v)+gamma 2 (gamma 0 v)=0 := by
  apply PiLp.ext
  intro k
  fin_cases k
  · change -(v 3)+v 3=0
    ring
  · change -(v 2)+v 2=0
    ring
  · change v 1+-(v 1)=0
    ring
  · change v 0+-(v 0)=0
    ring
private theorem cross03 (v:Spin) : gamma 0 (gamma 3 v)+gamma 3 (gamma 0 v)=0 := by
  apply PiLp.ext
  intro k
  fin_cases k
  · change (Complex.I)*(v 3)+(-Complex.I)*(v 3)=0
    ring
  · change (-Complex.I)*(v 2)+(Complex.I)*(v 2)=0
    ring
  · change (-Complex.I)*(v 1)+(Complex.I)*(v 1)=0
    ring
  · change (Complex.I)*(v 0)+(-Complex.I)*(v 0)=0
    ring
private theorem cross12 (v:Spin) : gamma 1 (gamma 2 v)+gamma 2 (gamma 1 v)=0 := by
  apply PiLp.ext
  intro k
  fin_cases k
  · change (-Complex.I)*(-(v 3))+(-Complex.I)*(v 3)=0
    ring
  · change (-Complex.I)*(-(v 2))+(-Complex.I)*(v 2)=0
    ring
  · change (Complex.I)*(v 1)+-((Complex.I)*(v 1))=0
    ring
  · change (Complex.I)*(v 0)+-((Complex.I)*(v 0))=0
    ring
private theorem cross13 (v:Spin) : gamma 1 (gamma 3 v)+gamma 3 (gamma 1 v)=0 := by
  apply PiLp.ext
  intro k
  fin_cases k
  · change (-Complex.I)*((Complex.I)*(v 3))+(-Complex.I)*((-Complex.I)*(v 3))=0
    ring
  · change (-Complex.I)*((-Complex.I)*(v 2))+(Complex.I)*((-Complex.I)*(v 2))=0
    ring
  · change (Complex.I)*((-Complex.I)*(v 1))+(Complex.I)*((Complex.I)*(v 1))=0
    ring
  · change (Complex.I)*((Complex.I)*(v 0))+(-Complex.I)*((Complex.I)*(v 0))=0
    ring

/-- Actual pointwise anticommutation of the two original plane Dirac
operators on every C² cover section, not an assumed abstract CAR domain. -/
theorem physical_D_cross_anticommute (m n:ℕ) (f:MagCoord→Spin)
    (hf:ContDiff ℝ 2 f) (x:MagCoord) :
    D m n 0 1 (D m n 2 3 f) x+D m n 2 3 (D m n 0 1 f) x=0 := by
  rw [D_cross_expansion m n 0 1 2 3 f hf,
      D_cross_expansion m n 2 3 0 1 f hf]
  rw [magnetic_cross_cov_commute m n 2 0 (by unfold crossPlane; decide) f hf,
      magnetic_cross_cov_commute m n 2 1 (by unfold crossPlane; decide) f hf,
      magnetic_cross_cov_commute m n 3 0 (by unfold crossPlane; decide) f hf,
      magnetic_cross_cov_commute m n 3 1 (by unfold crossPlane; decide) f hf]
  calc
    _ = (gamma 0 (gamma 2 (cov (magneticC m n) 0 (cov (magneticC m n) 2 f) x))+
         gamma 2 (gamma 0 (cov (magneticC m n) 0 (cov (magneticC m n) 2 f) x)))+
        (gamma 0 (gamma 3 (cov (magneticC m n) 0 (cov (magneticC m n) 3 f) x))+
         gamma 3 (gamma 0 (cov (magneticC m n) 0 (cov (magneticC m n) 3 f) x)))+
        (gamma 1 (gamma 2 (cov (magneticC m n) 1 (cov (magneticC m n) 2 f) x))+
         gamma 2 (gamma 1 (cov (magneticC m n) 1 (cov (magneticC m n) 2 f) x)))+
        (gamma 1 (gamma 3 (cov (magneticC m n) 1 (cov (magneticC m n) 3 f) x))+
         gamma 3 (gamma 1 (cov (magneticC m n) 1 (cov (magneticC m n) 3 f) x))) := by abel
    _ = _ := by
      rw [cross02,cross03,cross12,cross13]
      simp

end
end XuGap.MagneticDiracAnticommutator947
#print axioms XuGap.MagneticDiracAnticommutator947.cov_add
#print axioms XuGap.MagneticDiracAnticommutator947.cov_gamma
#print axioms XuGap.MagneticDiracAnticommutator947.cov_C1
#print axioms XuGap.MagneticDiracAnticommutator947.gamma_cov_diff
#print axioms XuGap.MagneticDiracAnticommutator947.D_cross_expansion
#print axioms XuGap.MagneticDiracAnticommutator947.physical_D_cross_anticommute
