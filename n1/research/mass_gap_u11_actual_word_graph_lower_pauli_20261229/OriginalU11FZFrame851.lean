import XuGap.OriginalU11RealGenerators851

/-! Exact same original FZ labels after the lower Pauli change.
The formal chiral bottom is primary barφ, not its trace anomaly.
The phase lam is the already fixed charge-conjugation matrix phase. -/
noncomputable section
open scoped ComplexConjugate
namespace XuGap.NativeSchwartz
variable {W:Type} [AddCommGroup W] [Module ℂ W]
  (q b : Fin 2→Module.End ℂ W) (lam c r:ℂ)
  (R:Fin 2→Fin 2→W)

def originalFZEpsilon851 (i j:Fin 2):ℂ :=
  if i=0 then if j=0 then 0 else 1 else if j=0 then -1 else 0

def originalFZLowerQ851 (i:Fin 2):Module.End ℂ W := (-(c*lam)) • b i
def originalFZLowerBar851 (i:Fin 2):Module.End ℂ W :=
  if i=0 then c • q 1 else (-c) • q 0

def originalFZOldJ851 (i j:Fin 2):W :=
  if j=0 then (-lam) • R i 1 else lam • R i 0

def originalFZLowerJ851 (i j:Fin 2):W :=
  if j=0 then lam • R 1 i else (-lam) • R 0 i

theorem originalFZLowerJ_entry851 (i j:Fin 2):
    originalFZLowerJ851 lam R i j =
      if i=0 then
        if j=0 then originalFZOldJ851 lam R 1 1 else -originalFZOldJ851 lam R 0 1
      else
        if j=0 then -originalFZOldJ851 lam R 1 0 else originalFZOldJ851 lam R 0 0 := by
  fin_cases i <;> fin_cases j <;> simp [originalFZLowerJ851,originalFZOldJ851]

theorem originalFZLowerJ_real851 (star:W→ₛₗ[starRingEnd ℂ] W)
    (h:∀ i j,star (originalFZOldJ851 lam R i j)=originalFZOldJ851 lam R j i)
    (i j:Fin 2):
    star (originalFZLowerJ851 lam R i j)=originalFZLowerJ851 lam R j i := by
  fin_cases i <;> fin_cases j <;>
    simp [originalFZLowerJ_entry851,h]

variable (barPhi:W) (barLambda:Fin 2→W)
  (J:Fin 2→Fin 2→Fin 2→W)

theorem originalFZPrimaryRAnti851
    (hlam:lam≠0)
    (hR:∀ a d i,q a (R d i)=J d i a -
      (((4*r)/3)*(lam⁻¹*originalFZEpsilon851 a d)) • barLambda i)
    (hJ:∀ i,J 0 i 1-J 1 i 0 =
      ((2*r)*(lam⁻¹*originalFZEpsilon851 1 0)) • barLambda i)
    (i:Fin 2):
    q 1 (R 0 i)-q 0 (R 1 i)=((2*r)/(3*lam)) • barLambda i := by
  rw [hR,hR]
  have h0 : J 0 i 1 - (((4*r)/3)*(lam⁻¹*originalFZEpsilon851 1 0)) • barLambda i -
      (J 1 i 0-(((4*r)/3)*(lam⁻¹*originalFZEpsilon851 0 1)) • barLambda i) =
      (J 0 i 1-J 1 i 0)+
        ((((4*r)/3)*(lam⁻¹*originalFZEpsilon851 0 1))-
          (((4*r)/3)*(lam⁻¹*originalFZEpsilon851 1 0))) • barLambda i := by module
  rw [h0,hJ,←add_smul]
  congr 1
  simp [originalFZEpsilon851]
  field_simp
  ring

theorem originalFZLowerChiral851 (h:∀ i,q i barPhi=0) (i:Fin 2):
    originalFZLowerBar851 q c i barPhi=0 := by
  fin_cases i <;> simp [originalFZLowerBar851,LinearMap.smul_apply,h]

theorem originalFZLowerWard851 (hlam:lam≠0)
    (hR:∀ a d i,q a (R d i)=J d i a -
      (((4*r)/3)*(lam⁻¹*originalFZEpsilon851 a d)) • barLambda i)
    (hJ:∀ i,J 0 i 1-J 1 i 0 =
      ((2*r)*(lam⁻¹*originalFZEpsilon851 1 0)) • barLambda i)
    (hL:∀ i,b i barPhi=barLambda i) (i:Fin 2):
    originalFZLowerBar851 q c 1 (originalFZLowerJ851 lam R i 0)-
      originalFZLowerBar851 q c 0 (originalFZLowerJ851 lam R i 1) =
      (-(2*r)/(3*lam)) • originalFZLowerQ851 b lam c i barPhi := by
  have hA:=originalFZPrimaryRAnti851 q lam r R barLambda J hlam hR hJ i
  simp [originalFZLowerBar851,originalFZLowerJ851,originalFZLowerQ851,
    LinearMap.smul_apply,hL,map_smul,smul_smul]
  calc
    _ = (c*lam) • (q 1 (R 0 i)-q 0 (R 1 i)) := by module
    _ = (-(2*r)/(3*lam)*(-(c*lam))) • barLambda i := by
      rw [hA,smul_smul]
      congr 1
      ring
    _ = _ := by
      rw [←neg_smul]
      congr 1
      ring

#print axioms XuGap.NativeSchwartz.originalFZLowerJ_entry851
#print axioms XuGap.NativeSchwartz.originalFZLowerJ_real851
#print axioms XuGap.NativeSchwartz.originalFZPrimaryRAnti851
#print axioms XuGap.NativeSchwartz.originalFZLowerChiral851
#print axioms XuGap.NativeSchwartz.originalFZLowerWard851
end XuGap.NativeSchwartz
