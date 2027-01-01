import ActualLemma11OptionalVariantExpansion432
import OriginalActualFullIncidentNativeCombined432
import Mathlib.LinearAlgebra.Matrix.Block

/-! Literal all-component used-coordinate Gaussian density of original
Lemma 11.1. First restrict full active Windows output to selected
physical Z indices only, then use actual projected graph fibers.
No inverse of principal precision, no independent fitted covariance,
no multiplication of per-factor Gaussian normalizers. Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.MagneticGrid XuGap.ActualGeneratedSeedGeometry851
open Matrix MeasureTheory
open scoped Matrix BigOperators

section FiniteDensity
variable {I C : Type}[Fintype I][DecidableEq I][Fintype C][DecidableEq C]

/-- Actual complex partition including its phase (not just modulus).
Exact diagonal whitening on the same real positive precision and
principal complex Gaussian branch b.re>0. -/
theorem actualComplexPartitionExact (Q:Matrix I I ℝ)(hQ:Q.PosDef)(b:ℂ)(hb:0<b.re):
    originalComplexPartition944 Q b=
    ((Real.sqrt Q.det)⁻¹:ℝ) *
      (((Real.pi:ℂ)/(b/2))^(1/2:ℂ))^(Fintype.card I):=by
  obtain ⟨M,u,hM,hq,_⟩:=originalWhitenTilt944 Q 0 hQ isHermitian_zero
  have hquad:∀z,originalRealQuadratic944 Q (M.toLin' z)=∑i,(z i)^2:=by
    intro z
    rw [originalRealQuadraticCongr944,hq,←diagonal_one,originalRealQuadraticDiagonal944]
    simp
  let f:=fun z:I→ℝ=>Complex.exp (-b*(originalRealQuadratic944 Q z:ℂ)/2)
  have hqmeas:=originalRealQuadraticMeas944 Q
  have hf:StronglyMeasurable f:=by dsimp [f]; exact (by fun_prop : Measurable
    (fun z=>Complex.exp (-b*(originalRealQuadratic944 Q z:ℂ)/2))).stronglyMeasurable
  have hform:∀z,f (M.toLin' z)=Complex.exp (∑i,-(b/2)*(z i:ℂ)^2):=by
    intro z
    change Complex.exp (-b*(originalRealQuadratic944 Q (M.toLin' z):ℂ)/2)=_
    rw [hquad]
    push_cast
    congr 1
    rw [Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  have hi:=originalCommonComplexChange944 M hM f hf
  simp_rw [hform] at hi
  rw [originalComplexDiagonal944 b hb,Finset.prod_const,Finset.card_univ] at hi
  have hd:=congrArg Matrix.det hq
  simp only [Matrix.det_mul,Matrix.det_one] at hd
  have hstar:(star M).det=M.det:=by
    change (Mᴴ).det=M.det
    rw [Matrix.det_conjTranspose]
    simp
  rw [hstar] at hd
  have hdet:Q.det=(M.det⁻¹)^2:=by
    field_simp [hM]
    nlinarith [hd]
  have hroot:Real.sqrt Q.det=|M.det⁻¹|:=by rw [hdet,Real.sqrt_sq_eq_abs]
  have hroot0:(Real.sqrt Q.det:ℂ)≠0:=by
    exact_mod_cast (Real.sqrt_pos.2 hQ.det_pos).ne'
  rw [←hroot] at hi
  change (((Real.pi:ℂ)/(b/2))^(1/2:ℂ))^(Fintype.card I)=
    (Real.sqrt Q.det:ℂ)*originalComplexPartition944 Q b at hi
  rw [hi]
  push_cast
  field_simp [hroot0]

/-- Precision fibers are exact inverses of the actual covariance
fibers, proved by block multiplication on the canonical sigma-fiber
bijection. No per-component covariance supplied independently. -/
theorem actualUsedPrecisionFibers (p:I→C)(Cov:Matrix I I ℝ)(hCov:Cov.PosDef)
    (hcross:∀i j,p i≠p j→ Cov i j=0):
    ∀i j,(Cov⁻¹) i j=
      if h:p i=p j then ((Cov.toSquareBlock p (p i))⁻¹)
        ⟨i,rfl⟩ ⟨j,h.symm⟩ else 0:=by
  classical
  let Fib:=fun c:C=>{i:I // p i=c}
  let e: (Σc,Fib c)≃I:=Equiv.sigmaFiberEquiv p
  let B:=fun c=>Cov.toSquareBlock p c
  have hB:∀c,(B c).PosDef:=fun c=>
    originalSelectedCovariancePD944 Cov hCov ⟨Subtype.val,Subtype.val_injective⟩
  have hdiag:Cov.submatrix e e=blockDiagonal' B:=by
    ext ⟨c,i⟩ ⟨d,j⟩
    by_cases h:c=d
    · subst d
      simp [B,e,Matrix.toSquareBlock_def,Matrix.blockDiagonal'_apply_eq]; rfl
    · rw [Matrix.blockDiagonal'_apply_ne B i j h]
      exact hcross i.1 j.1 (by simpa [i.2,j.2] using h)
  have hinv:(Cov.submatrix e e)⁻¹=blockDiagonal' (fun c=>(B c)⁻¹):=by
    apply Matrix.inv_eq_right_inv
    rw [hdiag,←Matrix.blockDiagonal'_mul]
    have he:(fun c=>B c*(B c)⁻¹)=(1:∀c,Matrix (Fib c) (Fib c) ℝ):=by
      funext c
      exact Matrix.mul_nonsing_inv _ (hB c).det_pos.ne'.isUnit
    rw [he,Matrix.blockDiagonal'_one]
  rw [Matrix.inv_submatrix_equiv] at hinv
  intro i j
  have h:=congrFun (congrFun hinv ⟨p i,⟨i,rfl⟩⟩) ⟨p j,⟨j,rfl⟩⟩
  have hcast : ∀ (c d : C) (hcd : c = d) (x : Fib d), cast (congrArg Fib hcd.symm) x = ⟨x.1, x.2.trans hcd.symm⟩ := by rintro c _ rfl x; rfl
  change (Cov⁻¹) i j = blockDiagonal' (fun c => (B c)⁻¹) ⟨p i, ⟨i, rfl⟩⟩ ⟨p j, ⟨j, rfl⟩⟩ at h
  by_cases he : p i = p j
  · rw [dif_pos he, h, Matrix.blockDiagonal'_apply]; dsimp only; rw [dif_pos he, hcast (p i) (p j) he ⟨j, rfl⟩]
  · rw [dif_neg he, h, Matrix.blockDiagonal'_apply_ne _ _ _ he]

/-- Full block determinant and complex partition product, including
empty fibers (det=1, dimension=0). This is finite block induction
through Mathlib BlockTriangular.det_fintype and exact complex phase
whitening; equivalent to iterating originalComplexPartitionFactor944. -/
theorem actualComplexPartitionFiberProduct (p:I→C)(Q:Matrix I I ℝ)
    (hQ:Q.PosDef)(hcross:∀i j,p i≠p j→Q i j=0)(b:ℂ)(hb:0<b.re):
    originalComplexPartition944 Q b=
      ∏c:C,originalComplexPartition944 (Q.toSquareBlock p c) b:=by
  classical
  letI:LinearOrder C:=LinearOrder.lift' (Fintype.equivFin C) (Fintype.equivFin C).injective
  have hBlock:∀c,(Q.toSquareBlock p c).PosDef:=fun c=>
    originalSelectedCovariancePD944 Q hQ ⟨Subtype.val,Subtype.val_injective⟩
  have ht:Q.BlockTriangular p:=fun _ _ h=>hcross _ _ (ne_of_gt h)
  have hd:=ht.det_fintype
  have hroot:Real.sqrt Q.det=∏c:C,Real.sqrt ((Q.toSquareBlock p c).det):=by
    rw [hd,Real.sqrt_prod _ (fun c _=>(hBlock c).det_pos.le)]
  have hcard:Fintype.card I=∑c:C,Fintype.card {i:I // p i=c}:=by
    rw [←Fintype.card_sigma]
    exact (Fintype.card_congr (Equiv.sigmaFiberEquiv p)).symm
  rw [actualComplexPartitionExact Q hQ b hb,hroot,hcard]
  simp_rw [actualComplexPartitionExact _ (hBlock _) b hb]
  push_cast
  rw [Finset.prod_mul_distrib,Finset.prod_inv_distrib,Finset.prod_pow_eq_pow_sum]

/-- Quadratic block sum on the actual fiber roster, with every real
coordinate exactly once. -/
theorem actualRealQuadraticFiberSum (p:I→C)(Q:Matrix I I ℝ)
    (hcross:∀i j,p i≠p j→Q i j=0)(z:I→ℝ):
    originalRealQuadratic944 Q z=
      ∑c:C,originalRealQuadratic944 (Q.toSquareBlock p c)
        (fun i:{i:I // p i=c}=>z i.1):=by
  classical
  unfold originalRealQuadratic944
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial]
  let e: (Σc:C,{i:I // p i=c})≃I:=Equiv.sigmaFiberEquiv p
  rw [←e.sum_comp]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [←e.sum_comp,Fintype.sum_sigma]
  rw [Fintype.sum_eq_single c]
  · rfl
  · intro d hd
    exact Finset.sum_eq_zero (fun j _=>by
      change Q i.1 j.1*z j.1=0
      rw [hcross _ _ (by simpa [i.2,j.2] using hd.symm),zero_mul])

/-- Full normalized complex density on same used numeric coordinates,
without any arbitrary independent normalized Gaussian factors. -/
theorem actualComplexDensityFiberProduct (p:I→C)(Cov:Matrix I I ℝ)
    (hCov:Cov.PosDef)(hcross:∀i j,p i≠p j→ Cov i j=0)
    (b:ℂ)(hb:0<b.re)(z:I→ℝ):
    (Complex.exp (-b*(originalRealQuadratic944 Cov⁻¹ z:ℂ)/2)/
      originalComplexPartition944 Cov⁻¹ b)=
    ∏c:C,(Complex.exp (-b*(originalRealQuadratic944 ((Cov.toSquareBlock p c)⁻¹)
      (fun i:{i:I // p i=c}=>z i.1):ℂ)/2)/
      originalComplexPartition944 ((Cov.toSquareBlock p c)⁻¹) b):=by
  classical
  have hprec:=actualUsedPrecisionFibers p Cov hCov hcross
  have hcrossQ:∀i j,p i≠p j→(Cov⁻¹) i j=0:=by
    intro i j h
    rw [hprec i j,dif_neg h]
  have hblock:∀c,(Cov⁻¹).toSquareBlock p c=(Cov.toSquareBlock p c)⁻¹:=by
    intro c
    ext ⟨i, hi⟩ ⟨j, hj⟩
    subst hi
    simp [Matrix.toSquareBlock_def, hprec, hj]
  rw [actualComplexPartitionFiberProduct p Cov⁻¹ hCov.inv hcrossQ b hb,
    actualRealQuadraticFiberSum p Cov⁻¹ hcrossQ z]
  simp_rw [hblock]
  push_cast
  rw [Finset.prod_div_distrib,←Complex.exp_sum]
  congr 2
  rw [Finset.mul_sum,Finset.sum_div]

end FiniteDensity

section ActualPhysical
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable {Seed K Optional I G R : Type}
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
  [DecidableEq I][DecidableEq G][Fintype I][Fintype G][Fintype R]
variable (S:ActualFiniteGasSelection (Seed:=Seed) (K:=K) (Optional:=Optional))
variable (D:ActualSelectedGasKey S→ActualOutputDecoratedRead N M)
variable (site:G→FSite N)(zread:ActualSelectedGasKey S→Finset I)

abbrev ActualPhysicalComponent:=actualSelectedGasComponents N M L cutN S D

def actualPhysicalComponentOf (v:ActualSelectedGasKey S):ActualPhysicalComponent N M L cutN S D:=
  ⟨actualSelectedGasComponent N M L cutN S D v,
    (actualSelectedGasComponentFamily_mem N M L cutN S D _).mpr ⟨v,rfl⟩⟩

theorem actualPhysicalComponentOf_exact (v u:ActualSelectedGasKey S):
    actualPhysicalComponentOf N M L cutN S D v=actualPhysicalComponentOf N M L cutN S D u↔
      (actualProjectedDecoratedComponents N M L cutN D).Reachable v u:=by
  constructor
  · intro h
    have hv:=actualSelectedGasComponent_self N M L cutN S D u
    have he : actualSelectedGasComponent N M L cutN S D v = actualSelectedGasComponent N M L cutN S D u := congrArg Subtype.val h
    exact (actualSelectedGasComponent_mem N M L cutN S D v u).mp (he.symm ▸ hv)
  · intro h
    apply Subtype.ext
    exact actualSelectedGasComponent_eq N M L cutN S D v u h

def actualPhysicalUsedComponent (i:actualSelectedUsedCoordinates zread):
    ActualPhysicalComponent N M L cutN S D:=
  actualPhysicalComponentOf N M L cutN S D (actualSelectedUsedCoordinateOwner zread i)

/-- Actual all-component no-cross on the SAME used principal covariance.
No need to assign owner on unused active regular coordinates. -/
theorem actualPhysicalUsedComponentNoCross
    (w:Windows I G)(A:Rows G R)
    (hW:∀v i,i∈zread v→∀g,g∈w.patch i→site g∈(D v).fine.windowReads)
    (i j:actualSelectedUsedCoordinates zread)
    (hne:actualPhysicalUsedComponent N M L cutN S D zread i≠
      actualPhysicalUsedComponent N M L cutN S D zread j):
    (actualUsedCoordinateWindow w (actualSelectedUsedCoordinates zread)).cov A i j=0:=by
  rw [actualUsedCoordinateCovariance]
  exact actualSelectedUsedCovarianceNoCross N M L cutN D
    (actualPhysicalComponentOf N M L cutN S D) site w A zread
    (actualPhysicalComponentOf_exact N M L cutN S D) hW i j hne

/-- Literal finite actual used marginal Gaussian factors over the
actual projected component family including zero-dimensional fibers.
The physical Gaussian/held/Haar/tag source before optional expansion
is the common selected law; only this used marginal density is split. -/
theorem actualPhysicalUsedGaussianDensity
    (w:Windows I G)(A:Rows G R)
    (hW:∀v i,i∈zread v→∀g,g∈w.patch i→site g∈(D v).fine.windowReads)
    (hCov:(w.cov A).PosDef)(b:ℂ)(hb:0<b.re)
    (z:actualSelectedUsedCoordinates zread→ℝ):
    let Cov:=(actualUsedCoordinateWindow w (actualSelectedUsedCoordinates zread)).cov A
    let p:=actualPhysicalUsedComponent N M L cutN S D zread
    Complex.exp (-b*(originalRealQuadratic944 Cov⁻¹ z:ℂ)/2)/originalComplexPartition944 Cov⁻¹ b =
      ∏c:ActualPhysicalComponent N M L cutN S D,
        Complex.exp (-b*(originalRealQuadratic944 ((Cov.toSquareBlock p c)⁻¹)
          (fun i:{i // p i=c}=>z i.1):ℂ)/2)/
          originalComplexPartition944 ((Cov.toSquareBlock p c)⁻¹) b:=by
  classical
  intro Cov p
  have hC:Cov.PosDef:=originalSelectedCovariancePD944 (w.cov A) hCov
    ⟨Subtype.val,Subtype.val_injective⟩
  exact actualComplexDensityFiberProduct p Cov hC
    (actualPhysicalUsedComponentNoCross N M L cutN S D site zread w A hW) b hb z

end ActualPhysical
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualPhysicalUsedGaussianDensity
