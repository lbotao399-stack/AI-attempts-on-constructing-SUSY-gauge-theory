import ActualChronologicalProjectedSupport432
import XuGap.OriginalActualJoinedCovariance944
import XuGap.OriginalMarkedJoinedGaussianFactor944

/-! Correct original OUTPUT-cell grouped selected covariance, including
literal output-only query roots. Complete support lifted back to every
full Gaussian coordinate by the actual compound parent; no color or
path-coordinate collapse. Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.MagneticGrid XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable (N M : ℕ+) (L:ℕ) (cutN:Paper.Lattice N)
variable {V G I C R : Type*} [Fintype G] [DecidableEq G] [Fintype R]
variable (D : V→ActualOutputDecoratedRead N M) (p : V→C) (site : G→FSite N)

def actualProjectedComponentCoordinateSupport (c:C) : Finset G := by
  classical
  exact Finset.univ.filter (fun g=>∃v,p v=c ∧ compoundNativeParent N M L cutN (site g)∈projectedDecoratedSupport N M L cutN (D v))

theorem actualProjectedCoordinateSupport_disjoint
    (hp:∀ v u,p v=p u ↔ (actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    {c d:C} (hne:c≠d) :
    Disjoint (actualProjectedComponentCoordinateSupport N M L cutN D p site c)
      (actualProjectedComponentCoordinateSupport N M L cutN D p site d) := by
  classical
  rw [Finset.disjoint_left]
  intro g hc hd
  obtain ⟨v,hv,hs⟩:=(Finset.mem_filter.mp hc).2
  obtain ⟨u,hu,ht⟩:=(Finset.mem_filter.mp hd).2
  exact hne (hv.symm.trans (((hp v u).mpr (actualProjectedSharedRead_join N M L cutN D v u (compoundNativeParent N M L cutN (site g)) hs ht)).trans hu))

/-- Literal selected window certificate from the actual component
partition and the original complete window read roster. The site
lift preserves the full numeric coordinate dimension. -/
def actualProjectedSelectedJoinedWindow (w : Windows I G) (owner : I→V)
    (hp:∀ v u,p v=p u ↔ (actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    (hW:∀i g,g∈w.patch i→site g∈(D (owner i)).fine.windowReads) :
    OriginalJoinedWindowSupport944 w C where
  component i := p (owner i)
  support := actualProjectedComponentCoordinateSupport N M L cutN D p site
  window i := by
    intro g hg
    classical
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,owner i,rfl,?_⟩
    exact actualProjectedFineReadMem N M L cutN _ (site g)
      (by simp [decoratedSupport,hW i g hg])
  separated _ _ h := actualProjectedCoordinateSupport_disjoint N M L cutN D p site hp h

theorem actualProjectedSelectedCovarianceNoCross (w : Windows I G) (A : Rows G R)
    (owner : I→V) (hp:∀ v u,p v=p u ↔ (actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    (hW:∀i g,g∈w.patch i→site g∈(D (owner i)).fine.windowReads)
    (i j:I) (hne:p (owner i)≠p (owner j)) :
    w.cov A i j=0 :=
  originalActualJoinedCovarianceZero944 w
    (actualProjectedSelectedJoinedWindow N M L cutN D p site w owner hp hW) A i j hne

#print axioms actualProjectedCoordinateSupport_disjoint
#print axioms actualProjectedSelectedCovarianceNoCross
end Step17Source.Occupied.HardTwo

namespace Step17Source.Occupied.HardTwo
open XuGap.MagneticGrid XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 Matrix
open scoped BigOperators
variable (N M : ℕ+) (L:ℕ) (cutN:Paper.Lattice N)
variable {V G I₁ I₂ C R : Type*} [Fintype G] [DecidableEq G] [Fintype R]
  [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
variable (D : V→ActualOutputDecoratedRead N M) (p : V→C) (site : G→FSite N)

/-- Same actual literal selected covariance, decomposed into its
true numeric restrictions, never a separate re-fit per component. -/
theorem actualProjectedSelectedCovarianceBlocks (w : Windows (I₁⊕I₂) G) (A : Rows G R)
    (owner : (I₁⊕I₂)→V) (hp:∀ v u,p v=p u ↔ (actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    (hW:∀i g,g∈w.patch i→site g∈(D (owner i)).fine.windowReads)
    (h:∀i:I₁,∀j:I₂,p (owner (.inl i))≠p (owner (.inr j))) :
    w.cov A = fromBlocks (w.cov A).toBlocks₁₁ 0 0 (w.cov A).toBlocks₂₂ :=
  originalActualJoinedCovarianceBlocks944 w
    (actualProjectedSelectedJoinedWindow N M L cutN D p site w owner hp hW) A h

theorem actualProjectedSelectedPrecisionBlocks (w : Windows (I₁⊕I₂) G) (A : Rows G R)
    (owner : (I₁⊕I₂)→V) (hp:∀ v u,p v=p u ↔ (actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    (hW:∀i g,g∈w.patch i→site g∈(D (owner i)).fine.windowReads)
    (h:∀i:I₁,∀j:I₂,p (owner (.inl i))≠p (owner (.inr j))) (hC:(w.cov A).PosDef) :
    (w.cov A)⁻¹=fromBlocks ((w.cov A).toBlocks₁₁)⁻¹ 0 0 ((w.cov A).toBlocks₂₂)⁻¹ := by
  let C0:=w.cov A
  have hB:C0=fromBlocks C0.toBlocks₁₁ 0 0 C0.toBlocks₂₂:=
    actualProjectedSelectedCovarianceBlocks N M L cutN D p site w A owner hp hW h
  have h1:C0.toBlocks₁₁.PosDef:=originalSelectedCovariancePD944 C0 hC (Function.Embedding.inl)
  have h2:C0.toBlocks₂₂.PosDef:=originalSelectedCovariancePD944 C0 hC (Function.Embedding.inr)
  change C0⁻¹=fromBlocks C0.toBlocks₁₁⁻¹ 0 0 C0.toBlocks₂₂⁻¹
  apply Matrix.inv_eq_right_inv
  conv_lhs=>lhs;rw [hB]
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
    Matrix.mul_nonsing_inv _ h1.det_pos.ne'.isUnit,
    Matrix.mul_nonsing_inv _ h2.det_pos.ne'.isUnit,Matrix.fromBlocks_one]

/-- The ONE actual complex Gaussian density factors on the exact
selected component coordinate blocks with their inherited
normalization. For Q=y⁻¹*C⁻¹ the coupling here is b=β/y. -/
theorem actualProjectedSelectedGaussianFactor (w : Windows (I₁⊕I₂) G) (A : Rows G R)
    (owner : (I₁⊕I₂)→V) (hp:∀ v u,p v=p u ↔ (actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    (hW:∀i g,g∈w.patch i→site g∈(D (owner i)).fine.windowReads)
    (h:∀i:I₁,∀j:I₂,p (owner (.inl i))≠p (owner (.inr j))) (hC:(w.cov A).PosDef)
    (b:ℂ) (hb:0<b.re) (x:I₁→ℝ) (y:I₂→ℝ):
    let Q:=(w.cov A)⁻¹
    let Q1:=((w.cov A).toBlocks₁₁)⁻¹
    let Q2:=((w.cov A).toBlocks₂₂)⁻¹
    Complex.exp (-b*(originalRealQuadratic944 Q (Sum.elim x y):ℂ)/2) /
        originalComplexPartition944 Q b =
      (Complex.exp (-b*(originalRealQuadratic944 Q1 x:ℂ)/2) /
        originalComplexPartition944 Q1 b) *
      (Complex.exp (-b*(originalRealQuadratic944 Q2 y:ℂ)/2) /
        originalComplexPartition944 Q2 b) := by
  intro Q Q1 Q2
  have hB:Q=fromBlocks Q1 0 0 Q2:=actualProjectedSelectedPrecisionBlocks N M L cutN D p site w A owner hp hW h hC
  have hQ:Q.PosDef:=hC.inv
  have h2:Q2.PosDef:=(originalSelectedCovariancePD944 _ hC (Function.Embedding.inr)).inv
  have hBQ:(fromBlocks Q1 (0:Matrix I₁ I₂ ℝ) (0:Matrix I₂ I₁ ℝ) Q2).PosDef:=hB ▸ hQ
  have hp0:=originalComplexPartitionFactor944 Q1 (0:Matrix I₁ I₂ ℝ) Q2 h2
    (by simpa using hBQ) b hb
  have hs:originalSchur944 Q1 (0:Matrix I₁ I₂ ℝ) Q2=Q1:=by simp [originalSchur944]
  rw [hs,Matrix.conjTranspose_zero] at hp0
  have hpart:originalComplexPartition944 Q b=
      originalComplexPartition944 Q1 b*originalComplexPartition944 Q2 b:=by rw [hB,hp0]
  have he:=originalSchurSquare944 Q1 (0:Matrix I₁ I₂ ℝ) Q2 h2 x y
  rw [hs,Matrix.conjTranspose_zero,Matrix.mul_zero,Matrix.zero_mulVec,zero_add] at he
  have hquad:originalRealQuadratic944 Q (Sum.elim x y)=
      originalRealQuadratic944 Q1 x+originalRealQuadratic944 Q2 y:=by rw [hB,he]
  rw [hquad,hpart,←mul_div_mul_comm]
  push_cast
  rw [←Complex.exp_add]
  congr 2
  ring

#print axioms actualProjectedSelectedCovarianceBlocks
#print axioms actualProjectedSelectedPrecisionBlocks
#print axioms actualProjectedSelectedGaussianFactor
end Step17Source.Occupied.HardTwo
