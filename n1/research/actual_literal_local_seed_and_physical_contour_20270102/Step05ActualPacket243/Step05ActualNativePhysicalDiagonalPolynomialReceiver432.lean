import Step05ActualNativePolarTensorReconstruct432
import Step05ActualNativePhysicalQuadraticPolynomial432

/-! Fixed actual finite stored-coordinate receiver. A genuine physical
homogeneous multilinear diagonal gives precisely its original
numbered subset polarization and actual full basis polynomial. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
variable {n:ℕ}[NeZero n]
local notation "V"=>RawTopPhysicalPotential432 n
local notation "S"=>RawTopNativePhysicalJetSlot432 n

theorem rawTopNativeDiagonalPolynomialReceiver432{k:ℕ}(M:MultilinearMap ℝ (fun _:Fin k=>V) ℝ)
    (P:V→ℝ)(hM:∀B:V,M (fun _=>B)=P B)(basis:S→V)(a:S→ℝ)(A:V)
    (hA:(∑q:S,a q•basis q)=A):
    P A=∑q:Fin k→S,rawTopNativePhysicalPolarized432 P (fun t=>basis (q t))*∏t:Fin k,a (q t):=by
  have h:=rawTopNativePolarTensorReconstruct432 M basis a
  rw [hA,hM] at h
  simp_rw [hM] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  unfold rawTopNativePhysicalPolarized432
  have hE(U:Finset (Fin k)):(∑j∈U,basis (q j))=(fun e c=>∑j∈U,basis (q j) e c):=by
    funext e c
    simp only [Finset.sum_apply]
  simp_rw [hE]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeDiagonalPolynomialReceiver432
