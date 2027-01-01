import OriginalActualSelectedCovarianceDerived851
import OriginalActualPhysicalWindowDecay851
import Mathlib.Tactic

/-! Original mean is -Rtilde^T j on the SAME full selected Gram.
Actual selected mean is its inherited coordinate restriction and its
affine residual is produced by the exact same window defect. -/
namespace XuGap.ActualSelectedWindowMean851
open Matrix XuGap.Sprint19 ActualSelectedGramWindowBinding851
 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851 ActualRowColQuadratic851
open scoped BigOperators
noncomputable section
variable {I G R:Type}[Fintype G][DecidableEq G][Fintype R]

def actualFullMean (A:Matrix G G ℝ)(O:NativeWindowRoster G)(j:G→ℝ):G→ℝ:=
  -(actualRtilde A O 0)ᵀ *ᵥ j

theorem actualMeanResidualIdentity (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)(j:G→ℝ):
    A *ᵥ actualFullMean A O j+j = -((A*(actualDefect A O 0)ᵀ*A⁻¹) *ᵥ j):=by
  have hSym:(A⁻¹)ᵀ=A⁻¹:=by
    have h:=hA.inv.1
    ext i k
    have hh:=congrArg (fun X:Matrix G G ℝ=>X i k) h
    simpa [Matrix.conjTranspose_apply] using hh
  have hInv:A*A⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  have hE:=congrArg Matrix.transpose (actualWindowErrorIdentity A hA O)
  rw [Matrix.transpose_mul,Matrix.transpose_sub,hSym] at hE
  have hMat:A*(actualDefect A O 0)ᵀ*A⁻¹=A*(actualRtilde A O 0)ᵀ-1:=by
    rw [Matrix.mul_assoc,hE,Matrix.mul_sub,hInv]
  unfold actualFullMean
  rw [hMat,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.neg_mulVec,Matrix.mulVec_neg,Matrix.mulVec_mulVec]
  abel

theorem actualOriginalSelectedMean (w:Windows I G)(A:Rows G R)(O:NativeWindowRoster G)
    (hO:∀ i:I,O.patch (w.loc i)=w.patch i)(i:I):
    w.mean A i=actualFullMean (fullSelectedGram w A) O (fullSelectedSource w A) (w.loc i):=by
  classical
  unfold Windows.mean actualFullMean
  rw [Matrix.neg_mulVec]
  simp only [Pi.neg_apply]
  congr 1
  rw [Matrix.mulVec, dotProduct]
  have he:(∑ x:G,(actualRtilde (fullSelectedGram w A) O 0)ᵀ (w.loc i) x*fullSelectedSource w A x)=
      ∑ x∈w.patch i,w.entry A i x*fullSelectedSource w A x:=by
    simp only [Matrix.transpose_apply]
    simp_rw [←actualSelectedRtildeEntry w A O hO i]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun x _ hx=>by simp [Windows.entry,hx])).symm
  rw [he]
  calc
    _ = ∑ x:w.patch i,w.entry A i x * fullSelectedSource w A x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [←actualSourceRestriction w A i x]
      simp [Windows.entry,x.property]
    _ = _ := (Finset.sum_subtype (p := fun x:G=>x∈w.patch i) (w.patch i) (fun _=>Iff.rfl)
        (fun x=>w.entry A i x * fullSelectedSource w A x)).symm

omit [DecidableEq G] in
theorem actualRowVectorBound (A:Matrix G G ℝ)(j:G→ℝ)(K B:ℝ)(hB:0≤B)
    (hA:rowCap A K)(hj:∀ x,|j x|≤B)(x:G):
    |(A *ᵥ j) x|≤K*B:=by
  rw [Matrix.mulVec,dotProduct]
  calc
    _≤∑ y:G,|A x y*j y|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ y:G,|A x y| * B:=by
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hj y) (abs_nonneg _)
    _=(∑ y:G,|A x y|)*B:=by rw [Finset.sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right (hA x) hB

theorem actualOriginalMeanResidualBound (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)
    (j:G→ℝ)(BA K ε B:ℝ)(hBA:0≤BA)(hK:0≤K)(hε:0≤ε)(hB:0≤B)
    (hArow:rowCap A BA)(hIrow:rowCap A⁻¹ K)
    (hEcol:colCap (actualDefect A O 0) ε)(hj:∀ x,|j x|≤B)(x:G):
    |(A *ᵥ actualFullMean A O j+j) x|≤BA*ε*K*B:=by
  have hErow:rowCap (actualDefect A O 0)ᵀ ε:=hEcol
  have hAE:=actualAbsRowMul A (actualDefect A O 0)ᵀ BA ε hBA hε hArow hErow
  have hF:=actualAbsRowMul (A*(actualDefect A O 0)ᵀ) A⁻¹ (BA*ε) K
    (mul_nonneg hBA hε) hK hAE hIrow
  rw [actualMeanResidualIdentity A hA O j,Pi.neg_apply,abs_neg]
  exact actualRowVectorBound _ j (BA*ε*K) B hB hF hj x

end
end XuGap.ActualSelectedWindowMean851
#print axioms XuGap.ActualSelectedWindowMean851.actualMeanResidualIdentity
#print axioms XuGap.ActualSelectedWindowMean851.actualOriginalSelectedMean
#print axioms XuGap.ActualSelectedWindowMean851.actualRowVectorBound
#print axioms XuGap.ActualSelectedWindowMean851.actualOriginalMeanResidualBound


/-! Exact E of the actual original ordered ratio and the same
window mean, not a new covariance inverse. Source-only. -/
namespace XuGap.ActualSelectedWindowMean851
open Matrix ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
  ActualPhysicalWindowDecay851 ActualPrincipalPathPower851 ActualRowColQuadratic851
open scoped BigOperators
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]

theorem actualOldRatioOriginalSymDefect432
    (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G):
    A*actualSymCovariance A O-1 =
      (1/2:ℝ) • (actualDefect A O 0 + A*(actualDefect A O 0)ᵀ*A⁻¹) :=by
  have hInv:A*A⁻¹=1:=Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  have hSym:(A⁻¹)ᵀ=A⁻¹:=by
    have hh:=hA.inv.1
    ext i j
    have he:=congrArg (fun X:Matrix G G ℝ=>X i j) hh
    simpa [Matrix.conjTranspose_apply] using he
  calc
    _=A*(actualSymCovariance A O-A⁻¹):=by rw [Matrix.mul_sub,hInv]
    _= _ :=by
      rw [actualSymErrorIdentity A hA O, Matrix.mul_smul, Matrix.mul_add,
        ←Matrix.mul_assoc A A⁻¹, hInv, Matrix.one_mul, Matrix.transpose_mul,
        hSym, Matrix.mul_assoc]

theorem actualOldRatioWeightCapMul432
    (d:G→G→ℝ)(s a b:ℝ)(hs:0≤s)(ha:0≤a)(hb:0≤b)
    (htri:∀i j k,d i j≤d i k+d k j)(F H:Matrix G G ℝ)
    (hF:rowCap (weightAbs d s F) a ∧ colCap (weightAbs d s F) a)
    (hH:rowCap (weightAbs d s H) b ∧ colCap (weightAbs d s H) b):
    rowCap (weightAbs d s (F*H)) (a*b) ∧
      colCap (weightAbs d s (F*H)) (a*b):=by
  let W:=weightAbs d s F*weightAbs d s H
  have hr:=actualAbsRowMul _ _ a b ha hb hF.1 hH.1
  have hc:=actualAbsColMul _ _ a b ha hb hF.2 hH.2
  have he:∀i j,|weightAbs d s (F*H) i j|≤|W i j|:=by
    intro i j
    rw [abs_of_nonneg (weightAbsNonneg _ _ _ _ _)]
    exact (actualWeightedMultiply d s hs htri F H i j).trans (le_abs_self _)
  exact ⟨fun i=>(Finset.sum_le_sum (fun j _=>he i j)).trans (hr i),
    fun j=>(Finset.sum_le_sum (fun i _=>he i j)).trans (hc j)⟩

theorem actualOldRatioWeightCapTranspose432
    (d:G→G→ℝ)(s a:ℝ)(hsym:∀i j,d i j=d j i)(F:Matrix G G ℝ)
    (hF:rowCap (weightAbs d s F) a ∧ colCap (weightAbs d s F) a):
    rowCap (weightAbs d s Fᵀ) a ∧ colCap (weightAbs d s Fᵀ) a:=by
  have he:weightAbs d s Fᵀ=(weightAbs d s F)ᵀ:=by
    ext i j
    simp [weightAbs,hsym i j]
  rw [he]
  exact ⟨hF.2,hF.1⟩

theorem actualOldRatioWeightCapHalfAdd432
    (d:G→G→ℝ)(s a b:ℝ)(F H:Matrix G G ℝ)
    (hF:rowCap (weightAbs d s F) a ∧ colCap (weightAbs d s F) a)
    (hH:rowCap (weightAbs d s H) b ∧ colCap (weightAbs d s H) b):
    rowCap (weightAbs d s ((1/2:ℝ)•(F+H))) ((a+b)/2) ∧
      colCap (weightAbs d s ((1/2:ℝ)•(F+H))) ((a+b)/2):=by
  have he:∀i j,|weightAbs d s ((1/2:ℝ)•(F+H)) i j|≤
    (|weightAbs d s F i j|+|weightAbs d s H i j|)/2:=by
    intro i j
    rw [abs_of_nonneg (weightAbsNonneg _ _ _ _ _),
      abs_of_nonneg (weightAbsNonneg _ _ _ _ _),
      abs_of_nonneg (weightAbsNonneg _ _ _ _ _)]
    simp only [weightAbs, Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,abs_mul,
      abs_of_nonneg (by norm_num:0≤(1/2:ℝ))]
    nlinarith only [mul_le_mul_of_nonneg_right (abs_add_le (F i j) (H i j))
        (Real.exp_nonneg (s*d i j))]
  constructor
  · intro i
    calc
      _≤∑j:G,(|weightAbs d s F i j|+|weightAbs d s H i j|)/2:=
        Finset.sum_le_sum (fun j _=>he i j)
      _≤_:=by rw [←Finset.sum_div,Finset.sum_add_distrib];linarith [hF.1 i,hH.1 i]
  · intro j
    calc
      _≤∑i:G,(|weightAbs d s F i j|+|weightAbs d s H i j|)/2:=
        Finset.sum_le_sum (fun i _=>he i j)
      _≤_:=by rw [←Finset.sum_div,Finset.sum_add_distrib];linarith [hF.2 j,hH.2 j]

theorem actualOldRatioOriginalSymDefectWeightCap432
    (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)
    (d:G→G→ℝ)(s a k ε:ℝ)(hs:0≤s)(ha:0≤a)(hk:0≤k)(hε:0≤ε)
    (htri:∀i j k,d i j≤d i k+d k j)(hsym:∀i j,d i j=d j i)
    (hAw:rowCap (weightAbs d s A) a ∧ colCap (weightAbs d s A) a)
    (hIw:rowCap (weightAbs d s A⁻¹) k ∧ colCap (weightAbs d s A⁻¹) k)
    (hDw:rowCap (weightAbs d s (actualDefect A O 0)) ε ∧
      colCap (weightAbs d s (actualDefect A O 0)) ε):
    rowCap (weightAbs d s (A*actualSymCovariance A O-1)) ((ε+a*ε*k)/2) ∧
      colCap (weightAbs d s (A*actualSymCovariance A O-1)) ((ε+a*ε*k)/2):=by
  let D:=actualDefect A O 0
  have hDt:=actualOldRatioWeightCapTranspose432 d s ε hsym D hDw
  have hAD:=actualOldRatioWeightCapMul432 d s a ε hs ha hε htri A Dᵀ hAw hDt
  have hM:=actualOldRatioWeightCapMul432 d s (a*ε) k hs (mul_nonneg ha hε) hk htri
    (A*Dᵀ) A⁻¹ hAD hIw
  rw [actualOldRatioOriginalSymDefect432 A hA O]
  exact actualOldRatioWeightCapHalfAdd432 d s ε (a*ε*k) D (A*Dᵀ*A⁻¹) hDw hM

end
end XuGap.ActualSelectedWindowMean851
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioOriginalSymDefect432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioOriginalSymDefectWeightCap432


/-! Numbered finite derivative jets on the same fixed actual
selected chart. Positive weighted row/column convolution.
This is purely the finite Leibniz receiver; actual smooth
primitive derivative data and external identities separate.
Source-only. -/
namespace XuGap.ActualSelectedWindowMean851
open Matrix ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
  ActualPhysicalWindowDecay851 ActualPrincipalPathPower851 ActualRowColQuadratic851
open scoped Matrix BigOperators
noncomputable section
variable {G Mark K:Type}[Fintype G][DecidableEq G][DecidableEq Mark][DecidableEq K]

def actualOldRatioWeightedCap432(d:G→G→ℝ)(s:ℝ)(M:Matrix G G ℝ)(c:ℝ):Prop:=
  rowCap (weightAbs d s M) c ∧ colCap (weightAbs d s M) c

theorem actualOldRatioWeightedCapFiniteSum432
    (d:G→G→ℝ)(s:ℝ)(S:Finset K)(F:K→Matrix G G ℝ)(c:K→ℝ)
    (h:∀k∈S,actualOldRatioWeightedCap432 d s (F k) (c k)):
    actualOldRatioWeightedCap432 d s (∑k∈S,F k) (∑k∈S,c k):=by
  have he(i j:G):|weightAbs d s (∑k∈S,F k) i j|≤
      ∑k∈S,|weightAbs d s (F k) i j|:=by
    simp only [weightAbs,Matrix.sum_apply,abs_mul,abs_abs,abs_of_nonneg (Real.exp_nonneg _)]
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_nonneg _)
  constructor
  · intro i
    calc
      _≤∑j:G,∑k∈S,|weightAbs d s (F k) i j|:=Finset.sum_le_sum (fun j _=>he i j)
      _=∑k∈S,∑j:G,|weightAbs d s (F k) i j|:=Finset.sum_comm
      _≤_:=Finset.sum_le_sum (fun k hk=>(h k hk).1 i)
  · intro j
    calc
      _≤∑i:G,∑k∈S,|weightAbs d s (F k) i j|:=Finset.sum_le_sum (fun i _=>he i j)
      _=∑k∈S,∑i:G,|weightAbs d s (F k) i j|:=Finset.sum_comm
      _≤_:=Finset.sum_le_sum (fun k hk=>(h k hk).2 j)

def actualOldRatioJetMul432
    (A B:Finset Mark→Matrix G G ℝ)(I:Finset Mark):Matrix G G ℝ:=
  ∑J∈I.powerset,A J*B (I\J)

def actualOldRatioJetPriceMul432
    (a b:Finset Mark→ℝ)(I:Finset Mark):ℝ:=
  ∑J∈I.powerset,a J*b (I\J)

theorem actualOldRatioJetPriceMulNonneg432
    (a b:Finset Mark→ℝ)(ha:∀I,0≤a I)(hb:∀I,0≤b I)(I:Finset Mark):
    0≤actualOldRatioJetPriceMul432 a b I:=by
  unfold actualOldRatioJetPriceMul432
  exact Finset.sum_nonneg (fun J _=>mul_nonneg (ha J) (hb _))

theorem actualOldRatioWeightedJetMul432
    (d:G→G→ℝ)(s:ℝ)(hs:0≤s)(htri:∀i j k,d i j≤d i k+d k j)
    (A B:Finset Mark→Matrix G G ℝ)(a b:Finset Mark→ℝ)
    (ha:∀I,0≤a I)(hb:∀I,0≤b I)
    (hA:∀I,actualOldRatioWeightedCap432 d s (A I) (a I))
    (hB:∀I,actualOldRatioWeightedCap432 d s (B I) (b I))(I:Finset Mark):
    actualOldRatioWeightedCap432 d s (actualOldRatioJetMul432 A B I)
      (actualOldRatioJetPriceMul432 a b I):=by
  unfold actualOldRatioJetMul432 actualOldRatioJetPriceMul432
  exact actualOldRatioWeightedCapFiniteSum432 d s I.powerset
    (fun J=>A J*B (I\J)) (fun J=>a J*b (I\J)) (fun J _=>
      actualOldRatioWeightCapMul432 d s (a J) (b (I\J)) hs (ha J) (hb _) htri
        (A J) (B (I\J)) (hA J) (hB _))

end
end XuGap.ActualSelectedWindowMean851

/-! Original actual fixed own-window exterior defect derivatives:
inside patch identically zero in the actual fixed germ, outside
the true derivative of A*Rtilde. One physical exponential
margin, no differentiating numerical absolute bounds.
Source-only. -/
namespace XuGap.ActualSelectedWindowMean851
open Matrix ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
  ActualPhysicalWindowDecay851 ActualPrincipalPathPower851 ActualRowColQuadratic851
open scoped Matrix BigOperators
noncomputable section
variable {G Mark:Type}[Fintype G][DecidableEq G][DecidableEq Mark]

theorem actualOldRatioExteriorJetWeightMargin432
    (d:G→G→ℝ)(s gap c:ℝ)(hs:0≤s)(hc:0≤c)
    (O:NativeWindowRoster G)(F D:Matrix G G ℝ)
    (hOutside:∀i j,(i ∉ O.patch j) → (gap ≤ d i j))
    (hInside:∀i j,(i∈O.patch j)→D i j=0)
    (hRead:∀i j,(i∉O.patch j)→D i j=F i j)
    (hF:actualOldRatioWeightedCap432 d (3*s) F c):
    actualOldRatioWeightedCap432 d (2*s) D (Real.exp (-s*gap)*c):=by
  have he(i j:G):|weightAbs d (2*s) D i j|≤
      Real.exp (-s*gap)*|weightAbs d (3*s) F i j|:=by
    by_cases hi:i∈O.patch j
    · simp [weightAbs,hInside i j hi]
      positivity
    · have hdist:=hOutside i j hi
      have hx:2*s*d i j≤ -s*gap+3*s*d i j:=by nlinarith [mul_le_mul_of_nonneg_left hdist hs]
      have hExp:=Real.exp_le_exp.mpr hx
      rw [Real.exp_add] at hExp
      simp only [weightAbs,hRead i j hi,abs_mul,abs_abs,abs_of_nonneg (Real.exp_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hExp (abs_nonneg _)).trans_eq (by ring)
  constructor
  · intro i
    calc
      _≤∑j:G,Real.exp (-s*gap)*|weightAbs d (3*s) F i j|:=
        Finset.sum_le_sum (fun j _=>he i j)
      _≤_:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hF.1 i) (Real.exp_nonneg _)
  · intro j
    calc
      _≤∑i:G,Real.exp (-s*gap)*|weightAbs d (3*s) F i j|:=
        Finset.sum_le_sum (fun i _=>he i j)
      _≤_:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hF.2 j) (Real.exp_nonneg _)

theorem actualOldRatioOriginalDefectJetWeight432
    (d:G→G→ℝ)(s gap:ℝ)(hs:0≤s)(htri:∀i j k,d i j≤d i k+d k j)
    (O:NativeWindowRoster G)
    (A R D:Finset Mark→Matrix G G ℝ)(a b:Finset Mark→ℝ)
    (ha:∀I,0≤a I)(hb:∀I,0≤b I)
    (hA:∀I,actualOldRatioWeightedCap432 d (3*s) (A I) (a I))
    (hR:∀I,actualOldRatioWeightedCap432 d (3*s) (R I) (b I))
    (hOutside:∀i j,(i ∉ O.patch j) → (gap ≤ d i j))
    (hInside:∀I i j,(i∈O.patch j)→D I i j=0)
    (hRead:∀I i j,(i∉O.patch j)→D I i j=actualOldRatioJetMul432 A R I i j)
    (I:Finset Mark):
    actualOldRatioWeightedCap432 d (2*s) (D I)
      (Real.exp (-s*gap)*actualOldRatioJetPriceMul432 a b I):=by
  exact actualOldRatioExteriorJetWeightMargin432 d s gap _ hs
    (actualOldRatioJetPriceMulNonneg432 a b ha hb I) O
    (actualOldRatioJetMul432 A R I) (D I) hOutside (hInside I) (hRead I)
    (actualOldRatioWeightedJetMul432 d (3*s) (by positivity) htri A R a b ha hb hA hR I)

end
end XuGap.ActualSelectedWindowMean851


/-! Same original E=(D+A Dᵀ U)/2, actual marked coefficient
identity on fixed smooth germ. Positive convolution of true
numbered A,D,U derivatives. External hId is literal derivative
of already proved original identity, not independent E cap.
Source-only. -/
namespace XuGap.ActualSelectedWindowMean851
open Matrix ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
  ActualPhysicalWindowDecay851 ActualPrincipalPathPower851 ActualRowColQuadratic851
open scoped Matrix BigOperators
noncomputable section
variable {G Mark:Type}[Fintype G][DecidableEq G][DecidableEq Mark]

def actualOldRatioSymDefectJetPrice432
    (a δ u:Finset Mark→ℝ)(I:Finset Mark):ℝ:=
  (δ I+actualOldRatioJetPriceMul432 (actualOldRatioJetPriceMul432 a δ) u I)/2

theorem actualOldRatioOriginalSymDefectJetCap432
    (d:G→G→ℝ)(s:ℝ)(hs:0≤s)(htri:∀i j k,d i j≤d i k+d k j)
    (hsym:∀i j,d i j=d j i)
    (A D U E:Finset Mark→Matrix G G ℝ)(a δ u:Finset Mark→ℝ)
    (ha:∀I,0≤a I)(hδ:∀I,0≤δ I)(hu:∀I,0≤u I)
    (hA:∀I,actualOldRatioWeightedCap432 d s (A I) (a I))
    (hD:∀I,actualOldRatioWeightedCap432 d s (D I) (δ I))
    (hU:∀I,actualOldRatioWeightedCap432 d s (U I) (u I))
    (hId:∀I,E I=(1/2:ℝ) • (D I+
      actualOldRatioJetMul432 (actualOldRatioJetMul432 A (fun J=>(D J)ᵀ)) U I))
    (I:Finset Mark):
    actualOldRatioWeightedCap432 d s (E I) (actualOldRatioSymDefectJetPrice432 a δ u I):=by
  let AD:=actualOldRatioJetMul432 A (fun J=>(D J)ᵀ)
  let ad:=actualOldRatioJetPriceMul432 a δ
  have hDt:∀J,actualOldRatioWeightedCap432 d s ((D J)ᵀ) (δ J):=
    fun J=>actualOldRatioWeightCapTranspose432 d s (δ J) hsym (D J) (hD J)
  have hAD:∀J,actualOldRatioWeightedCap432 d s (AD J) (ad J):=
    fun J=>actualOldRatioWeightedJetMul432 d s hs htri A (fun J=>(D J)ᵀ)
      a δ ha hδ hA hDt J
  have had:∀J,0≤ad J:=fun J=>actualOldRatioJetPriceMulNonneg432 a δ ha hδ J
  have hADU:=actualOldRatioWeightedJetMul432 d s hs htri AD U ad u had hu hAD hU I
  rw [hId I]
  exact actualOldRatioWeightCapHalfAdd432 d s (δ I)
    (actualOldRatioJetPriceMul432 ad u I) (D I) (actualOldRatioJetMul432 AD U I)
    (hD I) hADU

theorem actualOldRatioJetPriceMulLeftScale432
    (c:ℝ)(a b:Finset Mark→ℝ)(I:Finset Mark):
    actualOldRatioJetPriceMul432 (fun J=>c*a J) b I =
      c*actualOldRatioJetPriceMul432 a b I:=by
  simp only [actualOldRatioJetPriceMul432,mul_assoc,Finset.mul_sum]

theorem actualOldRatioJetPriceMulRightScale432
    (c:ℝ)(a b:Finset Mark→ℝ)(I:Finset Mark):
    actualOldRatioJetPriceMul432 a (fun J=>c*b J) I =
      c*actualOldRatioJetPriceMul432 a b I:=by
  simp only [actualOldRatioJetPriceMul432,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  ring

theorem actualOldRatioSymDefectJetPriceScale432(c:ℝ)(a δ u:Finset Mark→ℝ)(I:Finset Mark):
    actualOldRatioSymDefectJetPrice432 a (fun J=>c*δ J) u I =
      c*actualOldRatioSymDefectJetPrice432 a δ u I:=by
  unfold actualOldRatioSymDefectJetPrice432
  have he:actualOldRatioJetPriceMul432 a (fun J=>c*δ J)=
      fun J=>c*actualOldRatioJetPriceMul432 a δ J:=by
    funext J;exact actualOldRatioJetPriceMulRightScale432 c a δ J
  rw [he,actualOldRatioJetPriceMulLeftScale432]
  ring

end
end XuGap.ActualSelectedWindowMean851


/-! Actual original weighted selected mean residual
l=-A Dᵀ U j at each numbered derivative coefficient.
The full U expression is an estimate-only identity, not
a replacement of any literal raw/window read. Source-only. -/
namespace XuGap.ActualSelectedWindowMean851
open Matrix ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
  ActualPhysicalWindowDecay851 ActualPrincipalPathPower851 ActualRowColQuadratic851
open scoped Matrix BigOperators
noncomputable section
variable {G Mark:Type}[Fintype G][DecidableEq G][DecidableEq Mark]

theorem actualOldRatioWeightedCapVector432
    (d:G→G→ℝ)(s a b:ℝ)(hs:0≤s)(hd:∀i j,0≤d i j)(hb:0≤b)
    (A:Matrix G G ℝ)(v:G→ℝ)
    (hA:actualOldRatioWeightedCap432 d s A a)(hv:∀i,|v i|≤b)(i:G):
    |(A*ᵥv) i|≤a*b:=by
  have hEntry(j:G):|A i j|≤|weightAbs d s A i j|:=by
    simp only [weightAbs,abs_mul,abs_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp_iff.mpr (mul_nonneg hs (hd i j)))
  calc
    _≤∑j:G,|A i j*v j|:=by unfold Matrix.mulVec dotProduct;exact Finset.abs_sum_le_sum_abs _ _
    _≤∑j:G,|weightAbs d s A i j| * b:=by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hEntry j) (hv j) (abs_nonneg _) (abs_nonneg _)
    _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (hA.1 i) hb

def actualOldRatioJetMulVec432
    (M:Finset Mark→Matrix G G ℝ)(v:Finset Mark→G→ℝ)(I:Finset Mark):G→ℝ:=
  ∑J∈I.powerset,M J*ᵥv (I\J)

theorem actualOldRatioWeightedJetMulVec432
    (d:G→G→ℝ)(s:ℝ)(hs:0≤s)(hd:∀i j,0≤d i j)
    (A:Finset Mark→Matrix G G ℝ)(v:Finset Mark→G→ℝ)(a b:Finset Mark→ℝ)
    (hb:∀I,0≤b I)(hA:∀I,actualOldRatioWeightedCap432 d s (A I) (a I))
    (hv:∀I i,|v I i|≤b I)(I:Finset Mark)(i:G):
    |actualOldRatioJetMulVec432 A v I i|≤actualOldRatioJetPriceMul432 a b I:=by
  unfold actualOldRatioJetMulVec432 actualOldRatioJetPriceMul432
  rw [Finset.sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun J _=>actualOldRatioWeightedCapVector432 d s (a J) (b (I\J))
      hs hd (hb _) (A J) (v (I\J)) (hA J) (hv _) i))

theorem actualOldRatioOriginalMeanResidualJetCap432
    (d:G→G→ℝ)(s:ℝ)(hs:0≤s)(hd:∀i j,0≤d i j)
    (htri:∀i j k,d i j≤d i k+d k j)(hsym:∀i j,d i j=d j i)
    (A D U:Finset Mark→Matrix G G ℝ)(j l:Finset Mark→G→ℝ)
    (a δ u b:Finset Mark→ℝ)
    (ha:∀I,0≤a I)(hδ:∀I,0≤δ I)(hu:∀I,0≤u I)(hb:∀I,0≤b I)
    (hA:∀I,actualOldRatioWeightedCap432 d s (A I) (a I))
    (hD:∀I,actualOldRatioWeightedCap432 d s (D I) (δ I))
    (hU:∀I,actualOldRatioWeightedCap432 d s (U I) (u I))
    (hj:∀I i,|j I i|≤b I)
    (hId:∀I,l I= -actualOldRatioJetMulVec432
      (actualOldRatioJetMul432 (actualOldRatioJetMul432 A (fun J=>(D J)ᵀ)) U) j I)
    (I:Finset Mark)(i:G):
    |l I i|≤actualOldRatioJetPriceMul432
      (actualOldRatioJetPriceMul432 (actualOldRatioJetPriceMul432 a δ) u) b I:=by
  let AD:=actualOldRatioJetMul432 A (fun J=>(D J)ᵀ)
  let ad:=actualOldRatioJetPriceMul432 a δ
  have hDt:∀J,actualOldRatioWeightedCap432 d s ((D J)ᵀ) (δ J):=
    fun J=>actualOldRatioWeightCapTranspose432 d s (δ J) hsym (D J) (hD J)
  have hAD:∀J,actualOldRatioWeightedCap432 d s (AD J) (ad J):=
    fun J=>actualOldRatioWeightedJetMul432 d s hs htri A (fun J=>(D J)ᵀ)
      a δ ha hδ hA hDt J
  have had:∀J,0≤ad J:=fun J=>actualOldRatioJetPriceMulNonneg432 a δ ha hδ J
  have hADU:∀J,actualOldRatioWeightedCap432 d s (actualOldRatioJetMul432 AD U J)
      (actualOldRatioJetPriceMul432 ad u J):=
    fun J=>actualOldRatioWeightedJetMul432 d s hs htri AD U ad u had hu hAD hU J
  rw [hId I,Pi.neg_apply,abs_neg]
  exact actualOldRatioWeightedJetMulVec432 d s hs hd
    (actualOldRatioJetMul432 AD U) j (actualOldRatioJetPriceMul432 ad u) b hb hADU hj I i

end
end XuGap.ActualSelectedWindowMean851


/-! Numbered inverse derivative recurrence from literal A*U=1.
Actual derivative identity is a smooth fixed chart receipt.
The positive cost recurrence is finite and paid before the
true exterior/half-envelope theorem. One base inverse only.
Source-only. -/
namespace XuGap.ActualSelectedWindowMean851
open Matrix ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
  ActualPhysicalWindowDecay851 ActualPrincipalPathPower851 ActualRowColQuadratic851
open scoped Matrix BigOperators
noncomputable section
variable {G Mark:Type}[Fintype G][DecidableEq G][DecidableEq Mark]

theorem actualOldRatioWeightedCapNeg432
    (d:G→G→ℝ)(s c:ℝ)(F:Matrix G G ℝ)
    (hF:actualOldRatioWeightedCap432 d s F c):
    actualOldRatioWeightedCap432 d s (-F) c:=by
  have he:weightAbs d s (-F)=weightAbs d s F:=by
    ext i j;simp [weightAbs]
  unfold actualOldRatioWeightedCap432 at *
  rw [he]
  exact hF

theorem actualOldRatioInverseJetRecurrenceWeight432
    (d:G→G→ℝ)(s:ℝ)(hs:0≤s)(htri:∀i j k,d i j≤d i k+d k j)
    (A U:Finset Mark→Matrix G G ℝ)(a u:Finset Mark→ℝ)
    (ha:∀I,0≤a I)(hu:∀I,0≤u I)
    (hA:∀I,actualOldRatioWeightedCap432 d s (A I) (a I))
    (hU0:actualOldRatioWeightedCap432 d s (U ∅) (u ∅))
    (hRec:∀I,I.Nonempty→
      U I= -(U ∅*(∑J∈I.powerset.erase ∅,A J*U (I\J))))
    (hCost:∀I,I.Nonempty→
      u ∅*(∑J∈I.powerset.erase ∅,a J*u (I\J))≤u I)
    (I:Finset Mark):
    actualOldRatioWeightedCap432 d s (U I) (u I):=by
  induction I using Finset.strongInductionOn
  rename_i I ih
  by_cases hI:I.Nonempty
  · have hProd:∀J∈I.powerset.erase ∅,
        actualOldRatioWeightedCap432 d s (A J*U (I\J)) (a J*u (I\J)):=by
      intro J hJ
      have h0:J≠∅:=(Finset.mem_erase.mp hJ).1
      have hSub:J⊆I:=Finset.mem_powerset.mp (Finset.mem_erase.mp hJ).2
      have hss:I\J ⊂ I:=by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,?_⟩
        intro he
        obtain ⟨x,hx⟩:=Finset.nonempty_iff_ne_empty.mpr h0
        exact (Finset.mem_sdiff.mp (he.symm ▸ hSub hx)).2 hx
      exact actualOldRatioWeightCapMul432 d s (a J) (u (I\J)) hs
        (ha J) (hu _) htri (A J) (U (I\J)) (hA J) (ih _ hss)
    have hSum:=actualOldRatioWeightedCapFiniteSum432 d s (I.powerset.erase ∅)
      (fun J=>A J*U (I\J)) (fun J=>a J*u (I\J)) hProd
    have hpos:0≤∑J∈I.powerset.erase ∅,a J*u (I\J):=
      Finset.sum_nonneg (fun J _=>mul_nonneg (ha J) (hu _))
    have hM:=actualOldRatioWeightCapMul432 d s (u ∅) _ hs (hu ∅) hpos htri
      (U ∅) _ hU0 hSum
    rw [hRec I hI]
    have hN:=actualOldRatioWeightedCapNeg432 d s _ _ hM
    exact ⟨fun i=>(hN.1 i).trans (hCost I hI),fun j=>(hN.2 j).trans (hCost I hI)⟩
  · have he:I=∅:=Finset.not_nonempty_iff_eq_empty.mp hI
    simpa [he] using hU0

end
end XuGap.ActualSelectedWindowMean851

#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioOriginalSymDefect432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioWeightCapMul432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioWeightCapTranspose432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioWeightCapHalfAdd432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioOriginalSymDefectWeightCap432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioWeightedCapFiniteSum432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioJetPriceMulNonneg432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioWeightedJetMul432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioExteriorJetWeightMargin432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioOriginalDefectJetWeight432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioOriginalSymDefectJetCap432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioJetPriceMulLeftScale432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioJetPriceMulRightScale432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioSymDefectJetPriceScale432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioWeightedCapVector432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioWeightedJetMulVec432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioOriginalMeanResidualJetCap432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioWeightedCapNeg432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioInverseJetRecurrenceWeight432
