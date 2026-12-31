import ActualPrePointProfileRead432
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The actual compact, disjoined physical profiles make the
integrand continuous even ON the collision diagonal. A factor
vanishes on an entire neighborhood there. Thus the actual
separated W read pays the Bochner integrability required by the
all-profile point estimate, not a new integrability premise. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex MeasureTheory Filter Metric
open scoped Topology ContDiff SchwartzMap BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem actualInjectiveTupleOpen (k : ℕ) :
    IsOpen {x : Fin k→Space | Function.Injective x} := by
  classical
  let D (ij : Fin k×Fin k) : Set (Fin k→Space) :=
    if ij.1=ij.2 then Set.univ else {x | x ij.1≠x ij.2}
  have hD (ij : Fin k×Fin k) : IsOpen (D ij) := by
    by_cases h : ij.1=ij.2
    · simp [D,h]
    · simp only [D,if_neg h]
      exact isOpen_ne_fun (continuous_apply _) (continuous_apply _)
  have he : {x : Fin k→Space | Function.Injective x}=⋂ ij,D ij := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iInter]
    constructor
    · intro h ij
      by_cases he : ij.1=ij.2
      · simp [D,he]
      · simp only [D,if_neg he]
        exact fun hn=>he (h hn)
    · intro h i j hij
      by_contra he
      have h' := h (i,j)
      simp only [D,if_neg he] at h'
      exact h' hij
  rw [he]
  exact isOpen_iInter_of_finite hD

/-- A disjoined product is continuous where the actual point
kernel is smooth, and locally identically zero wherever its
coordinates collide. It also has genuine compact support. -/
theorem actualDisjoinedIndexedIntegrable (G : Points V)
    (smooth : ∀ k v,ContDiffOn ℝ ∞ (fun x=>G k x v) {x | Function.Injective x})
    {k : ℕ} (v : Fin k→V) (η : Fin k→Test)
    (hw : Disjoined (List.ofFn fun i=>(v i,η i))) :
    Integrable (fun x : Fin k→Space=>(∏ i,η i (x i))*G k x v) := by
  classical
  let F (x : Fin k→Space) := (∏ i,η i (x i))*G k x v
  have hcompact (i : Fin k) : HasCompactSupport (η i) :=
    hw.1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hpair := List.pairwise_ofFn.mp hw.2
  have hc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : Function.Injective x
    · have hG := (smooth k v).contDiffAt
        ((actualInjectiveTupleOpen k).mem_nhds hx)
      have hη : Continuous (fun y : Fin k→Space=>∏ i,η i (y i)) :=
        continuous_finsetProd _ fun i _=>(η i).continuous.comp (continuous_apply i)
      exact hη.continuousAt.mul hG.continuousAt
    · unfold Function.Injective at hx
      push Not at hx
      obtain ⟨i,j,hij,hne⟩ := hx
      have hd : Disjoint (tsupport (η i)) (tsupport (η j)) := by
        rcases lt_or_gt_of_ne hne with hlt|hgt
        · exact hpair hlt
        · exact (hpair hgt).symm
      have hout : x i∉tsupport (η i) ∨ x j∉tsupport (η j) := by
        by_contra hn
        push Not at hn
        rw [←hij] at hn
        exact Set.disjoint_left.mp hd hn.1 hn.2
      obtain ⟨p,hp⟩ : ∃ p : Fin k,x p∉tsupport (η p) := by
        rcases hout with h|h
        · exact ⟨i,h⟩
        · exact ⟨j,h⟩
      have he : ∀ᶠ y in 𝓝 x,y p∈(tsupport (η p))ᶜ :=
        (continuous_apply p).continuousAt
          ((isClosed_tsupport (η p)).isOpen_compl.mem_nhds hp)
      apply (continuousAt_const (y:=0)).congr_of_eventuallyEq
      filter_upwards [he] with y hy
      have hz : η p (y p)=0 := by
        by_contra hne
        exact hy (subset_closure hne)
      have hpz : (∏ i,η i (y i))=0 := Finset.prod_eq_zero (Finset.mem_univ p) hz
      simp [F,hpz]
  have hs : HasCompactSupport F := by
    let B : Set (Fin k→Space) := Set.pi Set.univ (fun i=>tsupport (η i))
    have hB : IsCompact B := isCompact_univ_pi fun i=>hcompact i
    have hsub : Function.support F⊆B := by
      intro x hx i _
      apply subset_closure
      intro hzero
      apply hx
      have hz : (∏ j,η j (x j))=0 := Finset.prod_eq_zero (Finset.mem_univ i) hzero
      simp [F,hz]
    exact hB.of_isClosed_subset isClosed_closure (closure_minimal hsub hB.isClosed)
  exact hc.integrable_of_hasCompactSupport hs

/-- Exact dependent List length and point-label tuple in the
literal target value, once the physical word is indexed. -/
theorem actualValueOfIndexed (G : Points V) {k : ℕ}
    (v : Fin k→V) (η : Fin k→Test) :
    value G (List.ofFn fun i=>(v i,η i))=
      ∫ x : Fin k→Space,(∏ i,η i (x i))*G k x v := by
  have aux : ∀ (w : Word V) (h : w.length = k),
      (∀ i : Fin w.length, w[i.val] = (v ⟨i.val, h ▸ i.isLt⟩, η ⟨i.val, h ▸ i.isLt⟩)) →
      value G w = ∫ x : Fin k → Space, (∏ i, η i (x i)) * G k x v := by
    intro w h hget
    cases h
    unfold value
    congr 1
    funext x
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      exact congrArg (fun p : V × Test => p.2 (x i)) (hget i)
    · congr 1
      funext i
      exact congrArg Prod.fst (hget i)
  exact aux _ List.length_ofFn (fun i => by simp)

/-- All-profile point limit is obtained from the actual all
Disjoined integral equality and smoothness of the constructed G.
No separate profile integrability or point-value input. -/
theorem actualPointValueFromSelectedIntegral (W : Word V→ℂ) (G : Points V)
    (read : ∀ w,Disjoined w→W w=value G w)
    (smooth : ∀ k v,ContDiffOn ℝ ∞ (fun x=>G k x v) {x | Function.Injective x})
    {k : ℕ} (x : Fin k→Space) (hx : Function.Injective x) (v : Fin k→V) :
    IsPointValue W x v (G k x v) := by
  apply actualPointValueFromRead W G x v hx
  · exact ((smooth k v).contDiffAt
      ((actualInjectiveTupleOpen k).mem_nhds hx)).continuousAt
  · intro η hw
    exact ⟨actualDisjoinedIndexedIntegrable G smooth v η hw,
      (read _ hw).trans (actualValueOfIndexed G v η)⟩

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
