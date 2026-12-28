import XuGap.NativeGWActualProjection947
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace XuGap.NativeGWLowRoster947
noncomputable section
open scoped BigOperators DirectSum InnerProductSpace
open XuGap.NativeGWPairEigenspace947 XuGap.NativeGWActualProjection947
variable {P Q:Type*}
 [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
 [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]

omit [FiniteDimensional ℂ P] in
theorem eig_eq_eigenspace (A:P→ₗ[ℂ]P) (l:ℂ):eig A l=Module.End.eigenspace A l:=by
  ext u
  exact (eig_mem A l u).trans Module.End.mem_eigenspace_iff.symm

def roster (A:P→ₗ[ℂ]P) (S:Finset ℂ):Submodule ℂ P:=⨆ l:S,eig A l.1

/-- Genuine finite-dimensional sum of distinct eigenspaces. This
does not count repeated eigenvalues as independent extra heights. -/
theorem roster_finrank (A:P→ₗ[ℂ]P) (S:Finset ℂ):
    Module.finrank ℂ (roster A S)=∑ l∈S,Module.finrank ℂ (eig A l):=by
  classical
  let V (l:S):Submodule ℂ P:=eig A l.1
  have hI:iSupIndep V:=by
    have h:=(Module.End.eigenspaces_iSupIndep A).comp (f:=fun l:S=>l.1) Subtype.coe_injective
    simpa only [Function.comp_def,V,eig_eq_eigenspace] using h
  have hj:Function.Injective (DirectSum.coeLinearMap V):=hI.dfinsupp_lsum_injective
  have hr:roster A S=LinearMap.range (DirectSum.coeLinearMap V):=(DirectSum.range_coeLinearMap (A:=V)).symm
  rw [hr,LinearMap.finrank_range_of_inj hj,Module.finrank_directSum]
  exact Finset.sum_attach S (fun l=>Module.finrank ℂ (eig A l))

omit [FiniteDimensional ℂ P] in
theorem eig_zero (A:P→ₗ[ℂ]P):eig A 0=LinearMap.ker A:=by
  rw [eig_eq_eigenspace,Module.End.eigenspace_zero]

/-- Exact distinct low-height rank difference through the actual
occupied idempotent. The common roster includes zero and excludes
one, as for a threshold strictly below unit height. -/
theorem actual_low_rank_difference (F:P×Q→ₗ[ℂ]P×Q) (hF:∀ w,F (F w)=F w)
    (S:Finset ℂ) (h0:0∈S) (h1:(1:ℂ)∉S):
    Module.finrank ℂ (roster (blockA F) S)+Module.finrank ℂ (LinearMap.ker (LinearMap.id-blockD F))=
      Module.finrank ℂ (roster (LinearMap.id-blockD F) S)+Module.finrank ℂ (LinearMap.ker (blockA F)):=by
  classical
  rw [roster_finrank,roster_finrank]
  have hp:=Finset.sum_erase_add _ (fun l=>Module.finrank ℂ (eig (blockA F) l)) h0
  have hq:=Finset.sum_erase_add _ (fun l=>Module.finrank ℂ (eig (LinearMap.id-blockD F) l)) h0
  have h:(∑ l∈S.erase 0,Module.finrank ℂ (eig (blockA F) l))=
      ∑ l∈S.erase 0,Module.finrank ℂ (eig (LinearMap.id-blockD F) l):=by
    apply Finset.sum_congr rfl
    intro l hl
    exact LinearEquiv.finrank_eq (actualPair F hF l (Finset.mem_erase.mp hl).1
      (fun he=>h1 (he ▸ (Finset.mem_erase.mp hl).2)))
  change (∑ l∈S.erase 0,Module.finrank ℂ (eig (blockA F) l))+Module.finrank ℂ (eig (blockA F) 0)=∑ l∈S,Module.finrank ℂ (eig (blockA F) l) at hp
  change (∑ l∈S.erase 0,Module.finrank ℂ (eig (LinearMap.id-blockD F) l))+Module.finrank ℂ (eig (LinearMap.id-blockD F) 0)=∑ l∈S,Module.finrank ℂ (eig (LinearMap.id-blockD F) l) at hq
  have hka:Module.finrank ℂ (eig (blockA F) 0)=Module.finrank ℂ (LinearMap.ker (blockA F)):=by rw [eig_zero]
  have hkb:Module.finrank ℂ (eig (LinearMap.id-blockD F) 0)=Module.finrank ℂ (LinearMap.ker (LinearMap.id-blockD F)):=by rw [eig_zero]
  calc
    _=(∑ l∈S.erase 0,Module.finrank ℂ (eig (blockA F) l))+Module.finrank ℂ (eig (blockA F) 0)+Module.finrank ℂ (eig (LinearMap.id-blockD F) 0):=by rw [hp,hkb]
    _=(∑ l∈S.erase 0,Module.finrank ℂ (eig (LinearMap.id-blockD F) l))+Module.finrank ℂ (eig (LinearMap.id-blockD F) 0)+Module.finrank ℂ (eig (blockA F) 0):=by rw [h]; omega
    _=_:=by rw [hq,hka]

end
end XuGap.NativeGWLowRoster947
#print axioms XuGap.NativeGWLowRoster947.eig_eq_eigenspace
#print axioms XuGap.NativeGWLowRoster947.roster_finrank
#print axioms XuGap.NativeGWLowRoster947.eig_zero
#print axioms XuGap.NativeGWLowRoster947.actual_low_rank_difference