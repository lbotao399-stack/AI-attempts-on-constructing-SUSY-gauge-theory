import Mathlib.Analysis.Distribution.SchwartzSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Countable approximation with exact support constraints

Use weighted derivative fields on the given compact set, including
order zero. The sample functions themselves satisfy the prescribed
support constraint. No density assertion across the boundary of the
compact set, nor a choice of smooth cutoff at that boundary, is needed.
-/

noncomputable section
open TopologicalSpace Topology Filter Set
namespace XuGap.CommonOS

abbrev Point := EuclideanSpace ℝ (Fin 4)
abbrev Probe := SchwartzMap Point ℂ
abbrev Orders := Finset (ℕ × ℕ)

def size (s : Orders) : Seminorm ℂ Probe :=
  s.sup (schwartzSeminormFamily ℂ Point ℂ)

abbrev Jet (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => Point) ℂ

theorem jet_finite (n : ℕ) : FiniteDimensional ℝ (Jet n) := by
  induction n with
  | zero =>
    exact FiniteDimensional.of_injective
      (continuousMultilinearCurryFin0 ℝ Point ℂ).toLinearEquiv.toLinearMap
      (continuousMultilinearCurryFin0 ℝ Point ℂ).injective
  | succ n ih =>
    letI : FiniteDimensional ℝ (Jet n) := ih
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Point) ℂ
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective

def view (K : Set Point) (f : Probe) (u : ℕ × ℕ) : C(K, Jet u.2) :=
  ⟨fun x => ‖(x : Point)‖ ^ u.1 • iteratedFDeriv ℝ u.2 f x,
    ((continuous_subtype_val.norm.pow _).smul
      (((f.smooth _).continuous_iteratedFDeriv le_rfl).comp continuous_subtype_val))⟩

theorem sub_support {f g : Probe} {K : Set Point} (hf : tsupport f ⊆ K)
    (hg : tsupport g ⊆ K) : tsupport (f - g) ⊆ K := by
  refine Set.Subset.trans ?_ (union_subset hf hg)
  refine closure_minimal ?_ (isClosed_closure.union isClosed_closure)
  intro x hx
  by_cases h : f x = 0
  · right
    apply subset_closure
    intro he
    exact hx (show f x - g x = 0 by rw [h,he,sub_zero])
  · exact Or.inl (subset_closure h)

theorem jet_sub (n : ℕ) (f g : Probe) (x : Point) :
    iteratedFDeriv ℝ n (f - g : Probe) x =
      iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n g x := by
  have hf : ContDiffAt ℝ n f x := (f.smooth n).contDiffAt
  have hg : ContDiffAt ℝ n (-⇑g) x := (g.smooth n).contDiffAt.neg
  rw [sub_eq_add_neg]
  change iteratedFDeriv ℝ n (⇑f + -⇑g) x = _
  rw [iteratedFDeriv_add_apply hf hg, iteratedFDeriv_neg_apply, sub_eq_add_neg]

theorem jet_control {K : Set Point} [CompactSpace K] {f g : Probe}
    (hf : tsupport f ⊆ K) (hg : tsupport g ⊆ K) (u : ℕ × ℕ) :
    schwartzSeminormFamily ℂ Point ℂ u (f - g) ≤ ‖view K f u - view K g u‖ := by
  refine SchwartzMap.seminorm_le_bound ℂ u.1 u.2 (f - g) (norm_nonneg (view K f u - view K g u)) ?_
  intro x
  by_cases hx : x ∈ K
  · refine le_trans ?_ (ContinuousMap.norm_coe_le_norm (view K f u - view K g u) ⟨x,hx⟩)
    change _ ≤ ‖‖x‖ ^ u.1 • iteratedFDeriv ℝ u.2 f x -
      ‖x‖ ^ u.1 • iteratedFDeriv ℝ u.2 g x‖
    rw [← smul_sub, ← jet_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  · have h : iteratedFDeriv ℝ u.2 (f - g : Probe) x = 0 := by
      by_contra ne
      exact hx (sub_support hf hg (support_iteratedFDeriv_subset u.2 ne))
    rw [h,norm_zero,mul_zero]
    exact norm_nonneg (view K f u - view K g u)

#print axioms XuGap.CommonOS.Point
#print axioms XuGap.CommonOS.Probe
#print axioms XuGap.CommonOS.Orders
#print axioms XuGap.CommonOS.size
#print axioms XuGap.CommonOS.Jet
#print axioms XuGap.CommonOS.jet_finite
#print axioms XuGap.CommonOS.view
#print axioms XuGap.CommonOS.sub_support
#print axioms XuGap.CommonOS.jet_sub
#print axioms XuGap.CommonOS.jet_control

end XuGap.CommonOS
