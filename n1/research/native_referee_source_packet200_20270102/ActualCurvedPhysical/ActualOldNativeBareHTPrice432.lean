import ActualOldNativeFiniteOpPrice432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open ActualOldNativeFiniteOpPrice432
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]

def actualOldNativeBareGammaMass432:ℝ:=1+∑μ:Fin 4,actualOldNativeSpinFiniteMass432 (gammaSpin μ)
def actualOldNativeBareHMass432:ℝ:=
  actualOldNativeSpinFiniteMass432 gradingSpin*(1+4*(4+3*actualOldNativeBareGammaMass432))
def actualOldNativeBareTMass432:ℝ:=1+actualOldNativeBareHMass432^2/256

theorem actualOldNativeSpinFiniteMassNonneg432(T:Matrix (Fin 4) (Fin 4) ℂ):
    0≤actualOldNativeSpinFiniteMass432 T:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>norm_nonneg _))
theorem actualOldNativeBareGammaMassNonneg432:0≤actualOldNativeBareGammaMass432:=by
  unfold actualOldNativeBareGammaMass432
  exact add_nonneg (by norm_num) (Finset.sum_nonneg (fun μ _=>actualOldNativeSpinFiniteMassNonneg432 _))
theorem actualOldNativeBareGammaMassLe432(μ:Fin 4):
    actualOldNativeSpinFiniteMass432 (gammaSpin μ)≤actualOldNativeBareGammaMass432:=by
  unfold actualOldNativeBareGammaMass432
  have h:=Finset.single_le_sum (fun j (_:j∈(Finset.univ:Finset (Fin 4)))=>
    actualOldNativeSpinFiniteMassNonneg432 (gammaSpin j)) (Finset.mem_univ μ)
  linarith
theorem actualOldNativeBareHMassNonneg432:0≤actualOldNativeBareHMass432:=by
  unfold actualOldNativeBareHMass432
  have hg:=actualOldNativeBareGammaMassNonneg432
  exact mul_nonneg (actualOldNativeSpinFiniteMassNonneg432 _) (by linarith)
theorem actualOldNativeBareTMassOneLe432:1≤actualOldNativeBareTMass432:=by
  unfold actualOldNativeBareTMass432
  linarith [sq_nonneg actualOldNativeBareHMass432]

theorem actualOldNativeBareCutHPrice432(cut:NativeSite n)(U:Config n):
    ActualOldNativeFiniteOpPrice432 (actualOldNativeBareCutH432 cut U) actualOldNativeBareHMass432:=by
  let S:=actualOldNativeBareCutShift432 cut U
  have hs(μ:Fin 4):ActualOldNativeFiniteOpPrice432 (S μ) 3:=actualOldNativeBareCutShiftPrice432 cut U μ
  have hlap(μ:Fin 4):ActualOldNativeFiniteOpPrice432
      (1-(1/2:ℂ) • (S μ+star (S μ))) 4:=by
    have h:=((hs μ).add (hs μ).adj).scale (-(1/2:ℂ))
    have hh:ActualOldNativeFiniteOpPrice432 (1+(-(1/2:ℂ)) • (S μ+star (S μ))) (1+‖-(1/2:ℂ)‖*(3+3)):=one.add h
    rw [sub_eq_add_neg,←neg_smul]
    convert hh using 1
    norm_num
  have hdiff(μ:Fin 4):ActualOldNativeFiniteOpPrice432
      ((1/2:ℂ) • (S μ-star (S μ))) 3:=by
    have h:=((hs μ).add ((hs μ).adj.scale (-1))).scale (1/2)
    rw [sub_eq_add_neg]
    convert h using 1
    · rw [neg_one_smul]
    · norm_num
  have hterm(μ:Fin 4):ActualOldNativeFiniteOpPrice432
      ((1-(1/2:ℂ) • (S μ+star (S μ)))+
        liftSpin (gammaSpin μ)*((1/2:ℂ) • (S μ-star (S μ)))) (4+3*actualOldNativeBareGammaMass432):=by
    have hsp:ActualOldNativeFiniteOpPrice432 (liftSpin (n:=n) (gammaSpin μ)) actualOldNativeBareGammaMass432:=
      (actualOldNativeLiftSpinPrice432 _).mono (actualOldNativeBareGammaMassLe432 μ)
    have hp:=hsp.mul (hdiff μ) actualOldNativeBareGammaMassNonneg432 (by norm_num)
    convert (hlap μ).add hp using 1 <;> ring
  have hx:=((one (n:=n)).scale (-1)).add
    (ActualOldNativeFiniteOpPrice432.sum Finset.univ _ (4+3*actualOldNativeBareGammaMass432) (fun μ _=>hterm μ))
  have hx':ActualOldNativeFiniteOpPrice432 (-1+∑μ:Fin 4,
      ((1-(1/2:ℂ) • (S μ+star (S μ)))+liftSpin (gammaSpin μ)*
        ((1/2:ℂ) • (S μ-star (S μ))))) (1+4*(4+3*actualOldNativeBareGammaMass432)):=by
    simpa [neg_one_smul] using hx
  unfold actualOldNativeBareCutH432 chir actualOldNativeBareHMass432
  exact (actualOldNativeLiftSpinPrice432 gradingSpin).mul hx' (actualOldNativeSpinFiniteMassNonneg432 _)
    (by have h:=actualOldNativeBareGammaMassNonneg432;linarith)

theorem actualOldNativeBareCutSlackPrice432(cut:NativeSite n)(U:Config n):
    ActualOldNativeFiniteOpPrice432 (actualOldNativeBareCutSlack432 cut U) actualOldNativeBareTMass432:=by
  have hh:=actualOldNativeBareCutHPrice432 cut U
  have h2:ActualOldNativeFiniteOpPrice432 ((actualOldNativeBareCutH432 cut U)^2) (actualOldNativeBareHMass432^2):=by
    simpa only [pow_two] using hh.mul hh actualOldNativeBareHMassNonneg432 actualOldNativeBareHMassNonneg432
  have h:=one.add (h2.scale (-(1/256:ℂ)))
  unfold actualOldNativeBareCutSlack432 slack actualOldNativeBareTMass432
  simpa [sub_eq_add_neg,neg_smul,div_eq_mul_inv,mul_comm] using h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCutHPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCutSlackPrice432
