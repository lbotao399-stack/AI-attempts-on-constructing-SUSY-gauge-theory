import TargetReconstruction.Statements.PointsFromWords
import Mathlib.Analysis.InnerProductSpace.LinearMap
import XuGap.OriginalU05OSCompletion851

/-! Actual selected *smeared* normalized word functional from the
physical period limit. Construct its reflection OS core BEFORE
postulating any off-diagonal point function G or PointLimit.
The only inputs are the already established selected finite
word reflection form and its positivity. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def HalfDisjoined (w : Word V) : Prop :=
  Disjoined w ∧ ∀ e ∈ w, ∀ x ∈ tsupport e.2, x 3 < 0

abbrev HalfDisjoinedWord := {w : Word V // HalfDisjoined w}

def actualHalfPair (W : Word V→ℂ) (refl : Word V→Word V)
    (x y : HalfDisjoinedWord (V:=V)→₀ℂ) : ℂ :=
  x.sum fun u a=>y.sum fun v b=>conj a*b*W (refl u.val++v.val)

theorem pair_nonneg_half (W : Word V→ℂ) (refl : Word V→Word V)
    (positive : ∀ n (c : Fin n→ℂ) (w : Fin n→Word V),
      (∀ i,HalfDisjoined (w i))→0≤(∑ i,∑ j,conj (c i)*c j*W (refl (w i)++w j)).re)
    (x : HalfDisjoinedWord (V:=V)→₀ℂ) : 0≤(actualHalfPair W refl x x).re := by
  classical
  let e := x.support.equivFin.symm
  have hp := positive _ (fun i=>x (e i)) (fun i=>(e i).1.1) (fun i=>(e i).1.2)
  convert hp using 2
  rw [actualHalfPair,Finsupp.sum,←Finset.sum_coe_sort,←e.sum_comp]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [Finsupp.sum,←Finset.sum_coe_sort,←e.sum_comp]

/-- The literal finite word core (the donor OS core proof with
G/Schwinger axioms removed). These two actual algebra inputs are
paid by the selected reflection matrix, not point reconstruction. -/
@[reducible] def actualHalfCore (W : Word V→ℂ) (refl : Word V→Word V)
    (herm : ∀ u v,HalfDisjoined u→HalfDisjoined v→conj (W (refl v++u))=W (refl u++v))
    (positive : ∀ n (c : Fin n→ℂ) (w : Fin n→Word V),
      (∀ i,HalfDisjoined (w i))→0≤(∑ i,∑ j,conj (c i)*c j*W (refl (w i)++w j)).re) :
    PreInnerProductSpace.Core ℂ (HalfDisjoinedWord (V:=V)→₀ℂ) where
  inner := actualHalfPair W refl
  conj_inner_symm x y := by
    change conj (actualHalfPair W refl y x)=actualHalfPair W refl x y
    simp only [actualHalfPair,Finsupp.sum,map_sum,map_mul,conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _=>Finset.sum_congr rfl fun v _=>?_
    rw [herm _ _ u.2 v.2,mul_comm (y v)]
  re_inner_nonneg := pair_nonneg_half W refl positive
  add_left x y z := by
    refine Finsupp.sum_add_index' (fun u=>by simp) fun u a b=>?_
    simp only [map_add,add_mul,Finsupp.sum_add]
  smul_left x y r := by
    change actualHalfPair W refl (r•x) y=conj r*actualHalfPair W refl x y
    rw [actualHalfPair,Finsupp.sum_smul_index' fun u=>by simp,actualHalfPair,Finsupp.mul_sum]
    refine Finsupp.sum_congr fun u _=>?_
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun v _=>?_
    simp only [smul_eq_mul,map_mul,mul_assoc]

theorem actualHalfPair_single (W : Word V→ℂ) (refl : Word V→Word V)
    (u v : HalfDisjoinedWord (V:=V)) :
    actualHalfPair W refl (.single u 1) (.single v 1)=W (refl u.val++v.val) := by
  simp [actualHalfPair]

/-- Exact OS completion of the same selected word form, with
absence of G in the type intentional. Hence this construction
cannot be circular in PointLimit.smooth. -/
theorem actualSelectedHalfDisjoinedCompletion
    (W : Word V→ℂ) (refl : Word V→Word V)
    (herm : ∀ u v,HalfDisjoined u→HalfDisjoined v→conj (W (refl v++u))=W (refl u++v))
    (positive : ∀ n (c : Fin n→ℂ) (w : Fin n→Word V),
      (∀ i,HalfDisjoined (w i))→0≤(∑ i,∑ j,conj (c i)*c j*W (refl (w i)++w j)).re) :
    ∃ (H : Type) (ng : NormedAddCommGroup H),
      letI : NormedAddCommGroup H := ng
      ∃ (ip : InnerProductSpace ℂ H),
        letI : InnerProductSpace ℂ H := ip
        ∃ (_ : CompleteSpace H) (read : (HalfDisjoinedWord (V:=V)→₀ℂ)→ₗ[ℂ] H),
          DenseRange read ∧
          (∀ u v : HalfDisjoinedWord (V:=V),⟪read (.single u 1),read (.single v 1)⟫_ℂ=
            W (refl u.val++v.val)) ∧
          (∀ x y,⟪read x,read y⟫_ℂ=actualHalfPair W refl x y) := by
  obtain ⟨H,ng,ip,cs,read,dr,inn,_⟩ :=
    XuGap.NativeSchwartz.originalU05OSCompletion851 (actualHalfCore W refl herm positive)
  refine ⟨H,ng,ip,cs,read,dr,?_,inn⟩
  intro u v
  rw [inn]
  exact actualHalfPair_single W refl u v

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualSelectedHalfDisjoinedCompletion

namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {V H : Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Exact vacuum on the broad actual completion. No ordered point
read, no spectral reconstruction and no timed density assumed. -/
theorem actualHalfDisjoinedVacuumRead
    (W : Word V→ℂ) (refl : Word V→Word V)
    (read : (HalfDisjoinedWord (V:=V)→₀ℂ)→ₗ[ℂ] H)
    (hGram : ∀ u v : HalfDisjoinedWord (V:=V),
      ⟪read (.single u 1),read (.single v 1)⟫_ℂ=W (refl u.val++v.val))
    (hEmpty : HalfDisjoined ([]:Word V)) (hrefl : refl []=[])
    (hW : W []=1) :
    ∃ (Ω : H) (vac : H→L[ℂ] ℂ), ‖Ω‖=1 ∧ ‖vac‖≤1 ∧
      Ω=read (.single ⟨[],hEmpty⟩ 1) ∧
      (∀ w : HalfDisjoinedWord (V:=V),vac (read (.single w 1))=W w.val) := by
  let e : HalfDisjoinedWord (V:=V) := ⟨[],hEmpty⟩
  let Ω := read (.single e 1)
  have hOmega : ⟪Ω,Ω⟫_ℂ=1 := by
    rw [Ω,hGram]
    simp [e,hrefl,hW]
  have hs : ‖Ω‖^2=(1:ℝ)^2 := by
    rw [norm_sq_eq_re_inner (𝕜:=ℂ),hOmega]
    norm_num
  have hnorm : ‖Ω‖=1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hs
  let vac := innerSL ℂ Ω
  have hvac : ‖vac‖≤1 := by rw [vac,innerSL_apply_norm,hnorm]
  refine ⟨Ω,vac,hnorm,hvac,rfl,?_⟩
  intro w
  rw [vac,innerSL_apply_apply,Ω,hGram]
  simp [e,hrefl]
end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfDisjoinedVacuumRead
