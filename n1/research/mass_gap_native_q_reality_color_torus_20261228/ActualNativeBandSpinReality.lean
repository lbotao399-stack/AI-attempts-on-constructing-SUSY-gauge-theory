import XuGap.ActualNativeBandSignHaar
import XuGap.NativeBandNegation947
namespace XuGap.ActualNativeBandSpinReality
noncomputable section
open scoped BigOperators
open XuGap.MagneticSpin947 XuGap.MagneticGammaHermitian947
open XuGap.NativeSmoothBandSpin947 XuGap.NativeActualSmoothBand947
open XuGap.NativeBandNegation947 XuGap.ActualNativeBandInvolution
open XuGap.ActualNativeBandHaar XuGap.ActualNativeBandSignHaar

theorem spinJ_gamma_actual (i:Fin 4) (v:Spin):spinJ (gamma i v)=gamma i (spinJ v):=by
  fin_cases i
  · exact spinJ_g1 v
  · exact spinJ_g2 v
  · exact spinJ_g3 v
  · exact spinJ_g4 v

theorem spinJ_gamma5 (v:Spin):spinJ (gamma5 v)=gamma5 (spinJ v):=by
  rw [gamma5_apply,gamma5_apply,spinJ_chirality]

theorem spinJ_sum_actual {ι:Type*} (s:Finset ι) (f:ι→Spin):
    spinJ (∑ i∈s,f i)=∑ i∈s,spinJ (f i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>
      simp only [Finset.sum_empty]
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [spinJ]
  | insert a s ha ih=>simp only [Finset.sum_insert ha,spinJ_add,ih]

theorem spinJ_realSlash (r:Fin 4→ℝ) (v:Spin):spinJ (realSlash r v)=realSlash r (spinJ v):=by
  rw [realSlash_apply,realSlash_apply,spinJ_sum_actual]
  apply Finset.sum_congr rfl
  intro i hi
  rw [spinJ_smul,Complex.star_def,Complex.conj_ofReal,spinJ_gamma_actual]

theorem graphEnergy_neg (r:Fin 4→ℝ):graphEnergy (-r)=graphEnergy r:=by
  simp [graphEnergy,realGraphSize,Pi.neg_apply]

theorem realSlash_neg (r:Fin 4→ℝ) (v:Spin):realSlash (-r) v=-(realSlash r v):=by
  rw [realSlash_apply,realSlash_apply]
  simp only [Pi.neg_apply,Complex.ofReal_neg,neg_smul,Finset.sum_neg_distrib]

theorem spinJ_signGraph (r:Fin 4→ℝ) (v:Spin):spinJ (signGraph r v)=signGraph (-r) (spinJ v):=by
  let a:ℝ:=2*graphEnergy r-1
  let b:ℂ:=2*Complex.I*(graphEnergy r:ℂ)
  have hB:star b=-b:=by
    unfold b
    simp only [star_mul,Complex.star_def,map_ofNat,Complex.conj_I,Complex.conj_ofReal]
    ring
  change spinJ ((a:ℂ) • gamma5 v+b • gamma5 (realSlash r v))=
    ((2*graphEnergy (-r)-1:ℝ):ℂ) • gamma5 (spinJ v)+
      (2*Complex.I*(graphEnergy (-r):ℂ)) • gamma5 (realSlash (-r) (spinJ v))
  rw [graphEnergy_neg,spinJ_add,spinJ_smul,spinJ_smul,spinJ_gamma5,spinJ_gamma5,
    spinJ_realSlash]
  have ha:star (a:ℂ)=(a:ℂ):=by rw [Complex.star_def,Complex.conj_ofReal]
  rw [ha,hB,realSlash_neg,map_neg,smul_neg,neg_smul]


theorem spinJ_neg_actual (v:Spin):spinJ (-v)=-spinJ v:=by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spinJ]

theorem spinJ_realBandSign (k:ℕ) (p:Fin 4→ℝ) (v:Spin):
    spinJ (realBandSign k p v)=realBandSign k (-p) (spinJ v):=by
  by_cases hp:p=0
  · subst p
    rw [neg_zero,realBandSign_zero]
    simp only [ContinuousLinearMap.neg_apply,spinJ_neg_actual,spinJ_gamma5]
  · rw [realBandSign_nonzero k p hp,realBandSign_nonzero k (-p) (neg_ne_zero.mpr hp),
      smoothBandWidth_neg,spinJ_signGraph]

def spinSign (i:Fin 4):ℝ:=if i=0 ∨ i=2 then 1 else -1

theorem spinJ_entry (v:Spin) (i:Fin 4):spinJ v i=(spinSign i:ℂ)*star (v (Fin.rev i)):=by
  fin_cases i
  · change star (v 3)=(1:ℂ)*star (v 3)
    simp
  · change -star (v 2)=((-1:ℝ):ℂ)*star (v 2)
    simp
  · change star (v 1)=(1:ℂ)*star (v 1)
    simp
  · change -star (v 0)=((-1:ℝ):ℂ)*star (v 0)
    simp

theorem spinJ_basis (j:Fin 4):spinJ (basisSpin j)=(spinSign (Fin.rev j):ℂ) • basisSpin (Fin.rev j):=by
  apply PiLp.ext
  intro i
  fin_cases i <;> fin_cases j <;> simp [spinSign,spinJ,basisSpin,Fin.rev,EuclideanSpace.single_apply]

theorem spinSign_sq (i:Fin 4):(spinSign i:ℂ)*(spinSign i:ℂ)=1:=by
  unfold spinSign
  split <;> norm_num

theorem realBandSign_entry_reality (k:ℕ) (p:Fin 4→ℝ) (i j:Fin 4):
    realBandSign k p (basisSpin j) i=
      ((spinSign (Fin.rev i)*spinSign (Fin.rev j):ℝ):ℂ)*
        star (realBandSign k (-p) (basisSpin (Fin.rev j)) (Fin.rev i)):=by
  have h:=congrArg (fun v:Spin=>v (Fin.rev i)) (spinJ_realBandSign k p (basisSpin j))
  change spinJ (realBandSign k p (basisSpin j)) (Fin.rev i)=
    realBandSign k (-p) (spinJ (basisSpin j)) (Fin.rev i) at h
  rw [spinJ_entry,Fin.rev_rev,spinJ_basis,map_smul] at h
  change (spinSign (Fin.rev i):ℂ)*star (realBandSign k p (basisSpin j) i)=
    (spinSign (Fin.rev j):ℂ)*realBandSign k (-p) (basisSpin (Fin.rev j)) (Fin.rev i) at h
  have ha:star (spinSign (Fin.rev i):ℂ)=(spinSign (Fin.rev i):ℂ):=by
    rw [Complex.star_def,Complex.conj_ofReal]
  have hb:star (spinSign (Fin.rev j):ℂ)=(spinSign (Fin.rev j):ℂ):=by
    rw [Complex.star_def,Complex.conj_ofReal]
  have h':=congrArg (fun z:ℂ=>star z) h
  change star ((spinSign (Fin.rev i):ℂ)*star (realBandSign k p (basisSpin j) i))=
    star ((spinSign (Fin.rev j):ℂ)*realBandSign k (-p) (basisSpin (Fin.rev j)) (Fin.rev i)) at h'
  rw [star_mul,star_mul,star_star,ha,hb] at h'
  have hh:(spinSign (Fin.rev i):ℂ)*realBandSign k p (basisSpin j) i=
      (spinSign (Fin.rev j):ℂ)*star (realBandSign k (-p) (basisSpin (Fin.rev j)) (Fin.rev i)):=by
    rw [mul_comm (spinSign (Fin.rev i):ℂ),h',mul_comm]
  push_cast
  calc
    _=(spinSign (Fin.rev i):ℂ)*((spinSign (Fin.rev i):ℂ)*realBandSign k p (basisSpin j) i):=by
      rw [←mul_assoc,spinSign_sq,one_mul]
    _=_:=by rw [hh,mul_assoc]

end
end XuGap.ActualNativeBandSpinReality
#print axioms XuGap.ActualNativeBandSpinReality.spinJ_gamma_actual
#print axioms XuGap.ActualNativeBandSpinReality.spinJ_gamma5
#print axioms XuGap.ActualNativeBandSpinReality.spinJ_sum_actual
#print axioms XuGap.ActualNativeBandSpinReality.spinJ_realSlash
#print axioms XuGap.ActualNativeBandSpinReality.graphEnergy_neg
#print axioms XuGap.ActualNativeBandSpinReality.realSlash_neg
#print axioms XuGap.ActualNativeBandSpinReality.spinJ_signGraph
#print axioms XuGap.ActualNativeBandSpinReality.spinJ_realBandSign
#print axioms XuGap.ActualNativeBandSpinReality.spinJ_entry
#print axioms XuGap.ActualNativeBandSpinReality.spinJ_basis
#print axioms XuGap.ActualNativeBandSpinReality.spinSign_sq
#print axioms XuGap.ActualNativeBandSpinReality.realBandSign_entry_reality
