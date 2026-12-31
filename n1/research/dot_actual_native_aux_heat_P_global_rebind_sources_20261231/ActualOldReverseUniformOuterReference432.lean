import ActualOldPhysicalCompleteReferenceBound432

/-! Original primary §11 pp134–137 REVERSE selected
outer reference. Fixed uniform site/bond tags and genuine
independent per-root tree law. Frozen fine links carry
probability Haar, so the raw-roster container parameter
is exactly zero, NOT physical beta or its real part.
The actual U-dependent predictor likelihood is kept in
the required owner/Used integrand. Never replace this
reference by conditional held-input tag weights. Source-only. -/
namespace XuGap
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link Config gaugeHaar)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteRepairSigned944
open XuGap.ActualStationaryCompleteRepairRead944
open XuGap.ActualRepairInstructionJoint948
open XuGap.ActualRepairInstructionCycleWeight948
noncomputable section

theorem actualOldFrozenHaarBondDensityZero432 (q v:SU2):
    originalNativeBondDensity944 0 q v=1:=by
  unfold originalNativeBondDensity944 originalNativeBondRaw944 originalNativeBondZ944
  simp [integral_const,measureReal_univ_eq_one]

theorem actualOldFrozenHaarRosterDensityZero432 {K:Type*}[Fintype K](Q V:K→SU2):
    originalRawRosterDensity944 0 Q V=1:=by
  unfold originalRawRosterDensity944
  simp [actualOldFrozenHaarBondDensityZero432]

variable {n m:ℕ}{S O:Type*}{A B T K:Type*}
  [Fintype A][Nonempty A][Fintype B][Nonempty B]
  [Fintype T][Fintype K]

/-- Reverse actual dϑ and frozen Haar raw roster. U is
the genuine held state read in the common chart, not the
variable fine U inside Used. Q is irrelevant to the Haar
density at zero; choose identity solely as a container
placeholder, NOT a physical predictor or block-noise fit.
The original physical likelihood/product remains in the
complete observer with the actual moving fine field. -/
def actualOldReverseUniformOuterRawStep432
    (U:S→Config n)(treeW:Site m→T→ℝ)
    (treeUnit:∀p,∑t:T,treeW p t=1)
    (out:S→OriginalWholeTag944 m A B (Site m→T)→(K→SU2)→O)
    (Adm:(O→ℂ)→Prop)
    (integral:∀x F,Adm F→∀R,
      Integrable (fun V:K→SU2=>F (out x R V)) (Measure.pi fun _ :K=>gaugeHaar)):
    CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=Site m→T) (K:=K) S O 0 where
  U:=U
  s:=fun _ _ _ a=>actualOldUniformReference432 A a
  b:=fun _ _ _ _ b=>actualOldUniformReference432 B b
  t:=fun _ _ _ _ t=>actualOldWholeTreeWeight432 (Equiv.refl _) treeW t
  Q:=fun _ _ _=>1
  out:=out
  hs:=fun _ _=>actualOldUniformReferenceUnit432 A
  hb:=fun _ _ _=>actualOldUniformReferenceUnit432 B
  ht:=fun _ _ _=>actualOldWholeTreeWeightUnit432 (Equiv.refl _) treeW treeUnit
  Adm:=Adm
  integral:=by
    intro x F hF R
    simpa [actualOldFrozenHaarRosterDensityZero432] using integral x F hF R

/-- Actual inverse-direction likelihood density relative to
uniform original reference. Multiplication by the uniform
mass restores the held physical conditional numerical weight
pointwise. At moving actual fine U this identity is inside
the original required/Used integrand, not an outer averaging
or normalization claim. -/
def actualOldSiteRelativeLikelihood432
    (ok:S→Config n→Site m→Prop)(eligible:S→Config n→Site m→A→Prop)
    (x:S)(U:Config n)(p:Site m)(a:A):ℝ :=
  (Fintype.card A:ℝ)*actualOldSiteBranchWeight432 ok eligible x U p a

theorem actualOldSiteRelativeLikelihood_weight432
    (ok:S→Config n→Site m→Prop)(eligible:S→Config n→Site m→A→Prop)
    (x:S)(U:Config n)(p:Site m)(a:A):
    actualOldUniformReference432 A a*actualOldSiteRelativeLikelihood432 ok eligible x U p a=
      actualOldSiteBranchWeight432 ok eligible x U p a:=by
  unfold actualOldUniformReference432 actualOldSiteRelativeLikelihood432
  have hc:(Fintype.card A:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  rw [←mul_assoc,inv_mul_cancel₀ hc,one_mul]

theorem actualOldSiteRelativeLikelihood_min432
    (ok:S→Config n→Site m→Prop)(eligible:S→Config n→Site m→A→Prop)
    (x:S)(U:Config n)(p:Site m)(a:A)(hp:ok x U p):
    actualOldSiteRelativeLikelihood432 ok eligible x U p a=1:=by
  unfold actualOldSiteRelativeLikelihood432 actualOldSiteBranchWeight432 actualOldUniformReference432
  simp [hp,show (Fintype.card A:ℝ)≠0 by exact_mod_cast Fintype.card_ne_zero]

/-- Actual one selected site likelihood cost, with genuine
physical eligibility existence at this moving field. This is
the cost of a factor INSIDE the selected Used/owner product. -/
theorem actualOldSiteRelativeLikelihood_bound432
    (ok:S→Config n→Site m→Prop)(eligible:S→Config n→Site m→A→Prop)
    (x:S)(U:Config n)(p:Site m)(a:A)
    (hne:¬ok x U p→∃i,eligible x U p i):
    0≤actualOldSiteRelativeLikelihood432 ok eligible x U p a∧
    actualOldSiteRelativeLikelihood432 ok eligible x U p a≤Fintype.card A:=by
  classical
  have hp:=actualOldSiteBranchWeightNonneg432 ok eligible x U p
  have hu:=actualOldSiteBranchWeightUnit432 ok eligible x U p hne
  have hle:actualOldSiteBranchWeight432 ok eligible x U p a≤1:=by
    rw [←hu]
    exact Finset.single_le_sum (fun i _=>hp i) (Finset.mem_univ a)
  unfold actualOldSiteRelativeLikelihood432
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (hp a),by
    simpa using mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (Fintype.card A) : (0:ℝ)≤_)⟩

variable {Box:Type*}[Fintype Box][Nonempty Box](JN:ℕ)

def actualOldBondRelativeLikelihood432
    (ok:S→Config n→(Site m→A)→Link m→Prop)(decode:Link m→(Fin JN→Box)→B)
    (x:S)(U:Config n)(a:Site m→A)(e:Link m)(b:B):ℝ :=
  (Fintype.card B:ℝ)*actualOldBondBranchWeight432 JN ok decode x U a e b

theorem actualOldBondRelativeLikelihood_weight432
    (ok:S→Config n→(Site m→A)→Link m→Prop)(decode:Link m→(Fin JN→Box)→B)
    (x:S)(U:Config n)(a:Site m→A)(e:Link m)(b:B):
    actualOldUniformReference432 B b*actualOldBondRelativeLikelihood432 JN ok decode x U a e b=
      actualOldBondBranchWeight432 JN ok decode x U a e b:=by
  unfold actualOldUniformReference432 actualOldBondRelativeLikelihood432
  have hc:(Fintype.card B:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  rw [←mul_assoc,inv_mul_cancel₀ hc,one_mul]

theorem actualOldBondRelativeLikelihood_min432
    (ok:S→Config n→(Site m→A)→Link m→Prop)(decode:Link m→(Fin JN→Box)→B)
    (x:S)(U:Config n)(a:Site m→A)(e:Link m)(b:B)(he:ok x U a e):
    actualOldBondRelativeLikelihood432 JN ok decode x U a e b=1:=by
  unfold actualOldBondRelativeLikelihood432 actualOldBondBranchWeight432 actualOldUniformReference432
  simp [he,show (Fintype.card B:ℝ)≠0 by exact_mod_cast Fintype.card_ne_zero]


/-- Actual bond likelihood cost at the one shared chosen site
tuple, inside the exact selected physical weight. Not an
independently integrated bond probability in the reverse law. -/
theorem actualOldBondRelativeLikelihood_bound432
    (ok:S→Config n→(Site m→A)→Link m→Prop)(decode:Link m→(Fin JN→Box)→B)
    (x:S)(U:Config n)(a:Site m→A)(e:Link m)(b:B):
    0≤actualOldBondRelativeLikelihood432 JN ok decode x U a e b∧
    actualOldBondRelativeLikelihood432 JN ok decode x U a e b≤Fintype.card B:=by
  classical
  have hp:=actualOldBondBranchWeightNonneg432 JN ok decode x U a e
  have hu:=actualOldBondBranchWeightUnit432 JN ok decode x U a e
  have hle:actualOldBondBranchWeight432 JN ok decode x U a e b≤1:=by
    rw [←hu]
    exact Finset.single_le_sum (fun i _=>hp i) (Finset.mem_univ b)
  unfold actualOldBondRelativeLikelihood432
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (hp b),by
    simpa using mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (Fintype.card B) : (0:ℝ)≤_)⟩

end
end XuGap
