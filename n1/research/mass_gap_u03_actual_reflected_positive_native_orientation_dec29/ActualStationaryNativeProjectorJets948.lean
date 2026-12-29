import XuGap.ActualStationaryGeneratedJets948
import Mathlib

/-! Literal degree-two normalized involution at an exactly flat
base. E=B²−1 has zero base term, so powers E³ and higher have no
coefficient ≤2. Ordered products of actual marks retained. -/
noncomputable section
namespace XuGap.ActualStationaryNativeProjectorJets948
open scoped Matrix
open XuGap.ActualStationaryGeneratedJets948
variable {I:Type*} [Fintype I] [DecidableEq I]
abbrev Op:=Matrix I I ℂ
abbrev J:=Jet (R:=Op (I:=I))

def scale (c:ℂ) (A:J (I:=I)):J (I:=I):=⟨c•A.c0,c•A.c1,c•A.c2⟩
def defect (A:J (I:=I)):J (I:=I):=ActualStationaryGeneratedJets948.sub (ActualStationaryGeneratedJets948.mul A A) ActualStationaryGeneratedJets948.one
def correction (A:J (I:=I)):J (I:=I):=
  ActualStationaryGeneratedJets948.add (ActualStationaryGeneratedJets948.sub ActualStationaryGeneratedJets948.one (scale (1/2) (defect A))) (scale (3/8) (ActualStationaryGeneratedJets948.mul (defect A) (defect A)))
def normalized (A:J (I:=I)):J (I:=I):=ActualStationaryGeneratedJets948.mul A (correction A)
def occupied (A:J (I:=I)):J (I:=I):=scale (1/2) (ActualStationaryGeneratedJets948.sub ActualStationaryGeneratedJets948.one (normalized A))

theorem defect_coeffs (A:J (I:=I)) (hA:A.c0*A.c0=1):
    (defect A).c0=0 ∧ (defect A).c1=A.c0*A.c1+A.c1*A.c0 ∧
    (defect A).c2=A.c0*A.c2+A.c1*A.c1+A.c2*A.c0 := by
  simp [defect,ActualStationaryGeneratedJets948.sub,ActualStationaryGeneratedJets948.mul,ActualStationaryGeneratedJets948.one,hA]

theorem correction_coeffs (A:J (I:=I)) (hA:A.c0*A.c0=1):
    (correction A).c0=1 ∧
    (correction A).c1= -((1/2:ℂ)•(defect A).c1) ∧
    (correction A).c2= -((1/2:ℂ)•(defect A).c2)+(3/8:ℂ)•((defect A).c1*(defect A).c1) := by
  have hE: (defect A).c0=0:=(defect_coeffs A hA).1
  simp [correction,ActualStationaryGeneratedJets948.add,ActualStationaryGeneratedJets948.sub,scale,ActualStationaryGeneratedJets948.mul,ActualStationaryGeneratedJets948.one,hE]

theorem normalized_coeffs (A:J (I:=I)) (hA:A.c0*A.c0=1):
    (normalized A).c0=A.c0 ∧
    (normalized A).c1=A.c0*(-((1/2:ℂ)•(defect A).c1))+A.c1 ∧
    (normalized A).c2=A.c0*(-((1/2:ℂ)•(defect A).c2)+(3/8:ℂ)•((defect A).c1*(defect A).c1))+
      A.c1*(-((1/2:ℂ)•(defect A).c1))+A.c2 := by
  obtain ⟨h0,h1,h2⟩:=correction_coeffs A hA
  simp [normalized,ActualStationaryGeneratedJets948.mul,h0,h1,h2]

theorem occupied_coeffs (A:J (I:=I)) (hA:A.c0*A.c0=1):
    (occupied A).c0=(1/2:ℂ)•(1-A.c0) ∧
    (occupied A).c1= -((1/2:ℂ)•(normalized A).c1) ∧
    (occupied A).c2= -((1/2:ℂ)•(normalized A).c2) := by
  simp [occupied,scale,ActualStationaryGeneratedJets948.sub,ActualStationaryGeneratedJets948.one,(normalized_coeffs A hA).1]

def jpow (A:J (I:=I)) : ℕ→J (I:=I)
  | 0=>ActualStationaryGeneratedJets948.one
  | n+1=>ActualStationaryGeneratedJets948.mul (jpow A n) A

theorem jpow_from_zero3 (E:J (I:=I)) (hE:E.c0=0) (n:ℕ):
    jpow E (n+3)=⟨0,0,0⟩ := by
  induction n with
  | zero =>
    apply jet_ext <;> simp [jpow,ActualStationaryGeneratedJets948.mul,ActualStationaryGeneratedJets948.one,hE]
  | succ n ih =>
    change ActualStationaryGeneratedJets948.mul (jpow E (n+3)) E=_
    rw [ih]
    apply jet_ext <;> simp [ActualStationaryGeneratedJets948.mul]

end XuGap.ActualStationaryNativeProjectorJets948
end
#print axioms XuGap.ActualStationaryNativeProjectorJets948.defect_coeffs
#print axioms XuGap.ActualStationaryNativeProjectorJets948.correction_coeffs
#print axioms XuGap.ActualStationaryNativeProjectorJets948.normalized_coeffs
#print axioms XuGap.ActualStationaryNativeProjectorJets948.occupied_coeffs
#print axioms XuGap.ActualStationaryNativeProjectorJets948.jpow_from_zero3
