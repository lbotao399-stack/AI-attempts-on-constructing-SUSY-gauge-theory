import XuGap.ActualStationaryRootPath948

/-! Original uniform pair frame derivative and root-normalized
predictor path register. The actual selected frame proof supplies
its first stationary force equation and pair path geometry; the
rooted coefficients then follow uniquely, with full reversal. -/
noncomputable section
namespace XuGap.ActualStationaryFramePredictor948
open scoped BigOperators
open XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open XuGap.ActualStationaryPathForceJets948 XuGap.ActualStationaryRootPath948
open XuGap.NativePTransitions947
variable {I K : Type*} [Fintype I] [Fintype K] [Nonempty I]

structure PairRegister (I K : Type*) [Fintype K] where
  site : I → Site
  path : I → I → K → List Step
  weight : I → I → K → ℝ
  endpoint : ∀ i j k, site i+displacement stepVector (path i j k)=site j
  norm : ∀ i j,∑ k,weight i j k=1
  positive : ∀ i j k,0≤weight i j k
  reverseIndex : I → I → K ≃ K
  reverse_path : ∀ i j k,path j i (reverseIndex i j k)=reversePath (path i j k)
  reverse_weight : ∀ i j k,weight j i (reverseIndex i j k)=weight i j k

def pairMean (R : PairRegister I K) (A : LinkLog) (i j : I) : Mat :=
  ∑ k,R.weight i j k • (actualLogs A (R.site i) (R.path i j k)).sum

omit [Fintype I] [Nonempty I] in
theorem pairMean_reverse (R : PairRegister I K) (A : LinkLog) (i j : I) :
    pairMean R A j i= -pairMean R A i j := by
  unfold pairMean
  rw [←(Equiv.sum_comp (R.reverseIndex i j) (fun k=>R.weight j i k • (actualLogs A (R.site j) (R.path j i k)).sum))]
  calc
    _ = ∑ k,-(R.weight i j k • (actualLogs A (R.site i) (R.path i j k)).sum) := by
      apply Finset.sum_congr rfl
      intro k _
      change R.weight j i (R.reverseIndex i j k) • (actualLogs A (R.site j) (R.path j i (R.reverseIndex i j k))).sum = _
      rw [R.reverse_weight,R.reverse_path,←R.endpoint i j k,logs_reverse,smul_neg]
    _ = _ := Finset.sum_neg_distrib

def rowMean (R : PairRegister I K) (A : LinkLog) (i : I) : Mat :=
  ((Fintype.card I:ℝ)⁻¹) • ∑ j,pairMean R A i j

def frameFirst (R : PairRegister I K) (A : LinkLog) (i : I) : Mat := -rowMean R A i

/-- Literal ordered pair force variation, both endpoints included.
At the mean-zero frame slice this is (2/p0)(ζ_i+rowMean_i). -/
def pairForce (R : PairRegister I K) (A : LinkLog) (ζ : I→Mat) (i : I) : Mat :=
  ((Fintype.card I:ℝ)^2)⁻¹ • ∑ j,
    ((ζ i-ζ j+pairMean R A i j)-(ζ j-ζ i+pairMean R A j i))

theorem pairForce_centered (R : PairRegister I K) (A : LinkLog) (ζ : I→Mat)
    (hz : ∑ i,ζ i=0) (i : I) :
    pairForce R A ζ i=(2/(Fintype.card I:ℝ)) • (ζ i+rowMean R A i) := by
  have hN : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold pairForce rowMean
  have he (j:I) : (ζ i-ζ j+pairMean R A i j)-(ζ j-ζ i+pairMean R A j i) =
      (2:ℝ) • (ζ i-ζ j+pairMean R A i j) := by
    rw [pairMean_reverse R A i j]
    module
  simp_rw [he,←Finset.smul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [hz]
  simp only [Finset.sum_const,Finset.card_univ,sub_zero]
  rw [←Nat.cast_smul_eq_nsmul ℝ]
  simp only [smul_add,smul_smul]
  congr 1
  · congr 1
    field_simp [hN.ne']; ring
  · congr 1
    field_simp [hN.ne']; ring

theorem frameFirst_unique (R : PairRegister I K) (A : LinkLog) (ζ : I→Mat)
    (hz : ∑ i,ζ i=0) (h : ∀ i,pairForce R A ζ i=0) : ζ=frameFirst R A := by
  funext i
  have hp := h i
  rw [pairForce_centered R A ζ hz i] at hp
  have hN : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have e : ζ i+rowMean R A i=0 := (smul_eq_zero.mp hp).resolve_left (by positivity)
  exact eq_neg_of_add_eq_zero_left e

/-- Exact product of the two original normalized finite path weights.
Every route endpoint is retained before either average. -/
theorem weighted_difference (w v : K→ℝ) (a b : K→Mat)
    (hw : ∑ k,w k=1) (hv : ∑ l,v l=1) :
    (∑ k,∑ l,(w k*v l) • (a k-b l))=(∑ k,w k • a k)-(∑ l,v l • b l) := by
  have h1 : (∑ k,∑ l,(w k*v l) • a k)=(∑ k,w k • a k) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [←Finset.sum_smul,←Finset.mul_sum,hv,mul_one]
  have h2 : (∑ k,∑ l,(w k*v l) • b l)=(∑ l,v l • b l) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [←Finset.sum_smul,←Finset.sum_mul,hw,one_mul]
  simp_rw [smul_sub,Finset.sum_sub_distrib]
  rw [h1,h2]

omit [Nonempty I] in
/-- Literal root-normalized minimizing frame is an average of paths
root→j→i, with second portion the true reverse of i→j. -/
theorem rooted_frame (R : PairRegister I K) (A : LinkLog) (root i : I) :
    frameFirst R A i-frameFirst R A root =
      ((Fintype.card I:ℝ)⁻¹) • ∑ j,∑ k,∑ l,
        (R.weight root j k*R.weight i j l) •
          (actualLogs A (R.site root) (R.path root j k++reversePath (R.path i j l))).sum := by
  have hp (j:I) : (∑ k,∑ l,(R.weight root j k*R.weight i j l) •
          (actualLogs A (R.site root) (R.path root j k++reversePath (R.path i j l))).sum) =
      pairMean R A root j-pairMean R A i j := by
    have hc (k l:K) := (root_connector A (R.site root) (R.site i) (R.path root j k) (R.path i j l)
      ((R.endpoint root j k).trans (R.endpoint i j l).symm)).2
    simp_rw [hc]
    exact weighted_difference _ _ _ _ (R.norm root j) (R.norm i j)
  simp_rw [hp,Finset.sum_sub_distrib,smul_sub]
  unfold frameFirst rowMean
  abel

omit [Fintype I] [Nonempty I] in
theorem rooted_frame_endpoint (R : PairRegister I K) (root i j : I) (k l:K) :
    R.site root+displacement stepVector (R.path root j k++reversePath (R.path i j l))=R.site i := by
  rw [disp_append,disp_reverse,←add_assoc,R.endpoint root j k,←R.endpoint i j l]
  abel

end XuGap.ActualStationaryFramePredictor948
end

#print axioms XuGap.ActualStationaryFramePredictor948.pairMean_reverse
#print axioms XuGap.ActualStationaryFramePredictor948.pairForce_centered
#print axioms XuGap.ActualStationaryFramePredictor948.frameFirst_unique
#print axioms XuGap.ActualStationaryFramePredictor948.rooted_frame
#print axioms XuGap.ActualStationaryFramePredictor948.rooted_frame_endpoint
