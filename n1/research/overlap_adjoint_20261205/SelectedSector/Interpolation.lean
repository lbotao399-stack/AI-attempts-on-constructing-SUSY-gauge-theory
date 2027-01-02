import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Choose a finite subset of the actual probes. Any unobservable
coefficient directions are discarded. The recovered data agree on
all probes whenever the data are in the range. -/
noncomputable section
open Set
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {I D : Type} [AddCommGroup D] [Module ℂ D]

structure Interpolation (r : I → D →ₗ[ℂ] ℂ) where
  m : ℕ
  pick : Fin m → I
  read : (Fin m → ℂ) →ₗ[ℂ] D
  predicts : ∀ x i, r i (read (fun j => r (pick j) x)) = r i x

variable {r : I → D →ₗ[ℂ] ℂ}

theorem sharp_exists [FiniteDimensional ℂ D] (r : I → D →ₗ[ℂ] ℂ) :
    ∃ a : Interpolation r, a.m = Module.finrank ℂ (Submodule.span ℂ (range r)) := by
  classical
  obtain ⟨f,hf,hs,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range r)
  choose k hk using hf
  let A := LinearMap.pi (fun j => r (k j))
  obtain ⟨L,e⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨T,hT⟩ := L.exists_extend
  refine ⟨⟨_,k,T,fun x i => ?_⟩,rfl⟩
  have h : A (T (A x)) = A x := by
    have h₁ : T (A x) = L (A.rangeRestrict x) := LinearMap.congr_fun hT (A.rangeRestrict x)
    rw [h₁]
    exact congrArg Subtype.val (LinearMap.congr_fun e (A.rangeRestrict x))
  have hz : r i ∈ Submodule.span ℂ (Set.range f) := by
    rw [hs]
    exact Submodule.subset_span ⟨i,rfl⟩
  change r i (T (A x)) = r i x
  generalize r i = u at hz ⊢
  induction hz using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j,rfl⟩ := hv
    rw [←hk j]
    exact congrFun h j
  | zero => simp
  | add u v _ _ he hg => simp [he,hg]
  | smul c u _ he => simp [he]

theorem interpolation_exists [FiniteDimensional ℂ D] (r : I → D →ₗ[ℂ] ℂ) :
    Nonempty (Interpolation r) := ⟨(sharp_exists r).choose⟩

variable (A : Interpolation r)

def Interpolation.apply (x : I → ℂ) := A.read (fun j => x (A.pick j))

theorem Interpolation.exact (x : D) (i : I) :
    r i (A.apply (fun j => r j x)) = r i x := A.predicts x i

theorem Interpolation.linear (i : I) (x : I → ℂ) :
    r i (A.apply x) = ∑ j, x (A.pick j) * r i (A.read (Pi.basisFun ℂ _ j)) := by
  simpa only [LinearMap.comp_apply,map_sum,map_smul,smul_eq_mul,
    Pi.basisFun_repr,Interpolation.apply] using
    (congrArg ((r i).comp A.read) ((Pi.basisFun ℂ _).sum_repr (fun j => x (A.pick j)))).symm

#print axioms XuGap.SelectedSector.Interpolation
#print axioms XuGap.SelectedSector.sharp_exists
#print axioms XuGap.SelectedSector.interpolation_exists
#print axioms XuGap.SelectedSector.Interpolation.apply
#print axioms XuGap.SelectedSector.Interpolation.exact
#print axioms XuGap.SelectedSector.Interpolation.linear
end XuGap.SelectedSector
