import ActualNativePhysicalLiftLen432
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
variable {I J K Read:Type}
def ActualNativePhysicalWeightDominatesLift432(A:ActualCountableColorPath I J Read)(a:ℝ):Prop:=
    ∀i j p,A.coeff i j p≠0→Real.exp (a*(actualOldNativeBandLiftLength432 (A.lift i j p):ℝ))≤A.weight i j p
namespace ActualNativePhysicalWeightDominatesLift432
variable {A:ActualCountableColorPath I J Read}{B:ActualCountableColorPath J K Read}{a:ℝ}
theorem mul (ha:0≤a)(u:ActualNativePhysicalWeightDominatesLift432 A a)(v:ActualNativePhysicalWeightDominatesLift432 B a):
    ActualNativePhysicalWeightDominatesLift432 (A.mul B) a:=by
  intro i k p hp
  have hA:A.coeff i p.1 p.2.1≠0:=fun he=>hp (by change A.coeff i p.1 p.2.1*B.coeff p.1 k p.2.2=0;rw [he,zero_mul])
  have hB:B.coeff p.1 k p.2.2≠0:=fun he=>hp (by change A.coeff i p.1 p.2.1*B.coeff p.1 k p.2.2=0;rw [he,mul_zero])
  have hl:actualOldNativeBandLiftLength432 ((A.mul B).lift i k p)≤
      actualOldNativeBandLiftLength432 (A.lift i p.1 p.2.1)+actualOldNativeBandLiftLength432 (B.lift p.1 k p.2.2):=by
    unfold actualOldNativeBandLiftLength432
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _=>Int.natAbs_add_le _ _)
  calc
    _≤Real.exp (a*((actualOldNativeBandLiftLength432 (A.lift i p.1 p.2.1):ℝ)+actualOldNativeBandLiftLength432 (B.lift p.1 k p.2.2))):=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) ha)
    _=Real.exp (a*(actualOldNativeBandLiftLength432 (A.lift i p.1 p.2.1):ℝ))*
      Real.exp (a*(actualOldNativeBandLiftLength432 (B.lift p.1 k p.2.2):ℝ)):=by rw [mul_add,Real.exp_add]
    _≤_:=mul_le_mul (u i p.1 p.2.1 hA) (v p.1 k p.2.2 hB) (Real.exp_nonneg _) (A.weight_nonneg i p.1 p.2.1)
theorem add{B:ActualCountableColorPath I J Read}(u:ActualNativePhysicalWeightDominatesLift432 A a)(v:ActualNativePhysicalWeightDominatesLift432 B a):
    ActualNativePhysicalWeightDominatesLift432 (A.add B) a:=by
  intro i j p hp
  cases p with | inl p=>exact u i j p hp | inr p=>exact v i j p hp
theorem scale (u:ActualNativePhysicalWeightDominatesLift432 A a)(z:ℂ):
    ActualNativePhysicalWeightDominatesLift432 (A.scale z) a:=by
  intro i j p hp
  exact u i j p (fun he=>hp (by change z•A.coeff i j p=0;rw [he,smul_zero]))
theorem adj (u:ActualNativePhysicalWeightDominatesLift432 A a):
    ActualNativePhysicalWeightDominatesLift432 A.adj a:=by
  intro j i p hp
  have hA:A.coeff i j p≠0:=fun he=>hp (by change (A.coeff i j p)ᴴ=0;rw [he,Matrix.conjTranspose_zero])
  have hh:=u i j p hA
  change Real.exp (a*(actualOldNativeBandLiftLength432 (-(A.lift i j p)):ℝ))≤A.weight i j p
  unfold actualOldNativeBandLiftLength432 at hh ⊢
  simpa only [Pi.neg_apply,Int.natAbs_neg] using hh
theorem one [DecidableEq I](a:ℝ):
    ActualNativePhysicalWeightDominatesLift432 (ActualCountableColorPath.one:ActualCountableColorPath I I Read) a:=by
  intro i j p hp
  simp [actualOldNativeBandLiftLength432,ActualCountableColorPath.one]
theorem zero(a:ℝ):ActualNativePhysicalWeightDominatesLift432 (ActualCountableColorPath.zero:ActualCountableColorPath I J Read) a:=by
  intro i j p hp
  exact p.elim
theorem pow [DecidableEq I]{A:ActualCountableColorPath I I Read}(ha:0≤a)(u:ActualNativePhysicalWeightDominatesLift432 A a):
    ∀k,ActualNativePhysicalWeightDominatesLift432 (A.pow k) a
  | 0=>one a
  | k+1=>u.mul ha (pow ha u k)
theorem series(c:ℕ→ℂ){A:ℕ→ActualCountableColorPath I J Read}
    (u:∀k,ActualNativePhysicalWeightDominatesLift432 (A k) a):
    ActualNativePhysicalWeightDominatesLift432 (ActualCountableColorPath.series c A) a:=by
  intro i j p hp
  exact ((u p.1).scale (c p.1)) i j p.2 hp
end ActualNativePhysicalWeightDominatesLift432
variable {m:ℕ}[NeZero m]
theorem actualNativePhysicalWeightDomOfLiftLen432 {A:ActualCountableColorPath I J Read}
    {f:I→NativeSite m}{g:J→NativeSite m}{s:Read→NativeSite m}{a:ℝ}
    {u:ActualNativePhysicalPathReach432 A f g s a}(ha:0≤a)(hu:ActualNativePhysicalLiftLen432 u):
    ActualNativePhysicalWeightDominatesLift432 A a:=by
  intro i j p hp
  rw [u.weight]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hu i j p hp) ha)
theorem actualNativePhysicalLiftLenOfWeightDom432 {A:ActualCountableColorPath I J Read}
    {f:I→NativeSite m}{g:J→NativeSite m}{s:Read→NativeSite m}{a:ℝ}
    {u:ActualNativePhysicalPathReach432 A f g s a}(ha:0<a)(hu:ActualNativePhysicalWeightDominatesLift432 A a):
    ActualNativePhysicalLiftLen432 u:=by
  intro i j p hp
  have h:=hu i j p hp
  rw [u.weight] at h
  have hl:=le_of_mul_le_mul_left (Real.exp_le_exp.mp h) ha
  exact_mod_cast hl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualNativePhysicalWeightDominatesLift432.mul
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalLiftLenOfWeightDom432
