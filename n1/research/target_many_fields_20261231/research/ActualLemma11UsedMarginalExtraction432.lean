import ActualLemma11ComplexConnectedFlaggedRestore432

/-! Actual full selected covariance marginal BEFORE graph splitting.
Coordinates unused by selected literal factors integrate to one by
the exact full Schur marginal, not by deleting full active rows.
First compound specialization fixes physical FineCol site map. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.MagneticGrid XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators
open Matrix MeasureTheory
variable {I G R : Type}[Fintype I][DecidableEq I][DecidableEq G][Fintype R]

/-- Original normalized density on the same selected numerical precision. -/
def actualComplexDensity {J : Type}[Fintype J][DecidableEq J]
    (Q:Matrix J J ℝ)(b:ℂ)(z:J→ℝ):ℂ:=
  Complex.exp (-b*(originalRealQuadratic944 Q z:ℂ)/2)/originalComplexPartition944 Q b

/-- Exact full coordinate permutation to used+unused, not an active
mask or fitted new covariance. -/
def actualUsedUnusedEquiv (U:Finset I):({i:I // i∈U}⊕{i:I // i∉U})≃I:=
  Equiv.sumCompl (fun i:I=>i∈U)

theorem actualComplexDensityReindex {J : Type}[Fintype J][DecidableEq J]
    (Q:Matrix I I ℝ)(hQ:Q.PosDef)(e:J≃I)(b:ℂ)(hb:0<b.re)(z:J→ℝ):
    actualComplexDensity Q b (z∘e.symm)=
      actualComplexDensity (Q.submatrix e e) b z:=by
  have hJ:(Q.submatrix e e).PosDef:=originalSelectedCovariancePD944 Q hQ e.toEmbedding
  have hp:originalComplexPartition944 Q b=originalComplexPartition944 (Q.submatrix e e) b:=by
    rw [actualComplexPartitionExact Q hQ b hb,actualComplexPartitionExact _ hJ b hb,
      Matrix.det_submatrix_equiv_self,Fintype.card_congr e]
  have hq:originalRealQuadratic944 Q (z∘e.symm)=originalRealQuadratic944 (Q.submatrix e e) z:=by
    unfold originalRealQuadratic944
    rw [Matrix.submatrix_mulVec_equiv]
    simp only [Pi.star_apply,star_trivial]
    simpa [Function.comp_def] using (comp_equiv_dotProduct_comp_equiv (z∘e.symm) (Q *ᵥ (z∘e.symm)) e).symm
  rw [actualComplexDensity,actualComplexDensity,hp,hq]

/-- Integrate every unused full regular column using exact Schur
marginal of the SAME full C. The used principal covariance is
definitionally the restricted output Windows covariance. -/
theorem actualUsedMarginalFromFullWindows
    (w:Windows I G)(A:Rows G R)(U:Finset I)(hCov:(w.cov A).PosDef)
    (b:ℂ)(hb:0<b.re)(x:U→ℝ):
    (∫ y:{i:I // i∉U}→ℝ,
      actualComplexDensity (w.cov A)⁻¹ b
        (Sum.elim x y∘(actualUsedUnusedEquiv U).symm))=
    actualComplexDensity ((actualUsedCoordinateWindow w U).cov A)⁻¹ b x:=by
  classical
  let e:=actualUsedUnusedEquiv U
  let Cov:=(w.cov A).submatrix e e
  let Q:=((w.cov A)⁻¹).submatrix e e
  have hQ:Q.PosDef:=originalSelectedCovariancePD944 (w.cov A)⁻¹ hCov.inv e.toEmbedding
  have hmul:Q*Cov=1:=by
    dsimp [Q,Cov]
    rw [Matrix.submatrix_mul_equiv,Matrix.nonsing_inv_mul _ hCov.det_pos.ne'.isUnit]
    exact Matrix.submatrix_one_equiv e
  have hU:Cov.toBlocks₁₁=(actualUsedCoordinateWindow w U).cov A:=by
    ext i j
    rfl
  have hD:Q.toBlocks₂₂.PosDef:=originalSelectedCovariancePD944 Q hQ (Function.Embedding.inr)
  have hHerm:Qᴴ=Q:=hQ.isHermitian
  have h21:Q.toBlocks₂₁=Q.toBlocks₁₂ᴴ:=by
    ext i j
    have he:=congrFun (congrFun hHerm (.inr i)) (.inl j)
    exact he.symm
  have hB:Q=fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₁₂ᴴ Q.toBlocks₂₂:=by
    rw [←h21,fromBlocks_toBlocks]
  have hSchur:=originalComplexMarginalNormalized944 Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₂
    hD Cov (hB ▸ hQ) (hB ▸ hmul) b hb x
  have hre : ∀ y, actualComplexDensity (w.cov A)⁻¹ b (Sum.elim x y ∘ e.symm) = actualComplexDensity Q b (Sum.elim x y) :=
    fun y => actualComplexDensityReindex (w.cov A)⁻¹ hCov.inv e b hb (Sum.elim x y)
  change (∫ y, actualComplexDensity (w.cov A)⁻¹ b (Sum.elim x y ∘ e.symm)) = _
  simp_rw [hre]
  simp_rw [actualComplexDensity]
  rw [hB, hSchur, hU]

section FirstPhysical
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed K Optional SSeed R' : Type}
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional][Fintype SSeed][Fintype R']
variable (S:ActualFiniteGasSelection (Seed:=Seed) (K:=K) (Optional:=Optional))
variable (D:ActualSelectedGasKey S→ActualOutputDecoratedRead N M)
variable (sites:SSeed→Finset (NativeSite M.val))(r:ℝ)(tree:FineLink N→Bool)(radius:ℕ)

abbrev FirstFullI:=ActiveCol N M L sites cutN r tree
local instance : DecidableEq (FirstFullI N M L cutN sites r tree) := Classical.decEq _
variable (zread:ActualSelectedGasKey S→Finset (FirstFullI N M L cutN sites r tree))

/-- Literal first physical FineCol site map g.1.1 (both hard half
links already included in D), and actual used marginal extraction
from full physical Gaussian law, no independent site map. -/
theorem actualFirstPhysicalUsedGaussianDensity
    (A:Rows (FineCol N) R')
    (hW:∀v i,i∈zread v→∀g,
      g∈(compoundWindows N M L sites cutN r tree radius).patch i→
        g.1.1∈(D v).fine.windowReads)
    (hCov:((compoundWindows N M L sites cutN r tree radius).cov A).PosDef)
    (b:ℂ)(hb:0<b.re)(x:actualSelectedUsedCoordinates zread→ℝ):
    let w:=compoundWindows N M L sites cutN r tree radius
    let U:=actualSelectedUsedCoordinates zread
    let Cov:=(actualUsedCoordinateWindow w U).cov A
    let p:=actualPhysicalUsedComponent N M L cutN S D zread
    (∫y:{i:FirstFullI N M L cutN sites r tree // i∉U}→ℝ,
      actualComplexDensity (w.cov A)⁻¹ b (Sum.elim x y∘(actualUsedUnusedEquiv U).symm))=
      ∏c:ActualPhysicalComponent N M L cutN S D,
        actualComplexDensity ((Cov.toSquareBlock p c)⁻¹) b
          (fun i:{i // p i=c}=>x i.1):=by
  classical
  intro w U Cov p
  rw [actualUsedMarginalFromFullWindows w A U hCov b hb x]
  exact actualPhysicalUsedGaussianDensity N M L cutN S D (fun g:FineCol N=>g.1.1)
    zread w A hW hCov b hb x

end FirstPhysical
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualUsedMarginalFromFullWindows
#print axioms Step17Source.Occupied.HardTwo.actualFirstPhysicalUsedGaussianDensity
