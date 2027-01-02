import Step05ActualNativePolarMultilinearExact432

/-! Symmetric numbered polarization is exactly a multilinear form
without assuming the original multilinear form symmetric. Its finite
coordinate tensor reconstructs the original diagonal polynomial. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {V:Type}[AddCommMonoid V][Module ℝ V]
variable {k:ℕ}

def rawTopNativeSymmetricPolarForm432(M:MultilinearMap ℝ (fun _:Fin k=>V) ℝ):
    MultilinearMap ℝ (fun _:Fin k=>V) ℝ:=
  (k.factorial:ℝ)⁻¹ • ∑σ:Equiv.Perm (Fin k),M.domDomCongr σ

theorem rawTopNativeSymmetricPolarFormExact432(M:MultilinearMap ℝ (fun _:Fin k=>V) ℝ)(v:Fin k→V):
    rawTopNativeSymmetricPolarForm432 M v=
      (∑S:Finset (Fin k),(-1:ℝ)^(k-S.card)*M (fun _=>∑j∈S,v j))/(k.factorial:ℝ):=by
  rw [rawTopNativePolarMultilinearSum432]
  simp [rawTopNativeSymmetricPolarForm432,MultilinearMap.domDomCongr_apply,div_eq_mul_inv,mul_comm]

theorem rawTopNativeSymmetricPolarFormDiagonal432(M:MultilinearMap ℝ (fun _:Fin k=>V) ℝ)(v:V):
    rawTopNativeSymmetricPolarForm432 M (fun _=>v)=M (fun _=>v):=by
  rw [rawTopNativeSymmetricPolarFormExact432]
  exact rawTopNativePolarMultilinearExact432 M (fun _=>v) (fun _=>rfl)

theorem rawTopNativePolarTensorReconstruct432{S:Type}[Fintype S]
    (M:MultilinearMap ℝ (fun _:Fin k=>V) ℝ)
    (basis:S→V)(p:S→ℝ):
    M (fun _=>∑s:S,p s•basis s)=
      ∑q:Fin k→S,
        ((∑A:Finset (Fin k),(-1:ℝ)^(k-A.card)*M (fun _=>∑j∈A,basis (q j)))/(k.factorial:ℝ))*
        ∏i:Fin k,p (q i):=by
  classical
  let M':=rawTopNativeSymmetricPolarForm432 M
  rw [←rawTopNativeSymmetricPolarFormDiagonal432 M]
  have h:=M'.map_sum (fun (_:Fin k)(s:S)=>p s•basis s)
  rw [h]
  apply Finset.sum_congr rfl
  intro q _
  rw [M'.map_smul_univ]
  rw [show M' (fun i=>basis (q i))=
    (∑A:Finset (Fin k),(-1:ℝ)^(k-A.card)*M (fun _=>∑j∈A,basis (q j)))/(k.factorial:ℝ) from
      rawTopNativeSymmetricPolarFormExact432 M (fun i=>basis (q i))]
  simp [smul_eq_mul,mul_comm]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSymmetricPolarFormExact432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSymmetricPolarFormDiagonal432
#print axioms Step17Source.Occupied.Marked.rawTopNativePolarTensorReconstruct432
