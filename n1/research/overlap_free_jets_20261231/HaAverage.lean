import HaOrbit

/-!
# Haar projection computed inside the finite raw polynomial space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
open LatticeDag.Symmetry

theorem average_read {n : ℕ} (P : Raw) (h : P ∈ rawDim n) :
    ∃ Q ∈ rawDim n, ∀ f : Module.Dual ℂ Raw,
      f Q = ∫ u : SU2, f (turn u⁻¹ P) ∂gaugeHaar := by
  let V := rawDim n
  let b := finBasis ℂ V
  let p (u : SU2) : V := ⟨turn u⁻¹ P,turn_mem _ h⟩
  let c := fun i (u : SU2) => b.repr (p u) i
  have ct (i) : Continuous (c i) := by
    obtain ⟨g,hg⟩ := (b.coord i).exists_extend
    have e : c i = fun u => g (turn u⁻¹ P) := by
      funext u
      exact (DFunLike.congr_fun hg (p u)).symm
    rw [e]
    exact (continuous_orbit P g).comp continuous_inv
  let Q : V := ∑ i, (∫ u, c i u ∂gaugeHaar) • b i
  refine ⟨Q.val,Q.property,fun f => ?_⟩
  let F := f.comp V.subtype
  change F Q = ∫ u : SU2, F (p u) ∂gaugeHaar
  have eq (u) : F (p u) = ∑ i, c i u * F (b i) := by
    simpa only [map_sum,map_smul,smul_eq_mul,c] using (congrArg F (b.sum_repr (p u))).symm
  simp only [Q,eq,map_sum,map_smul,smul_eq_mul]
  rw [integral_finset_sum _ (fun i _ =>
    ((ct i).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [integral_mul_const]

theorem projection {n : ℕ} {P Q : Raw} (h : Q ∈ rawDim n)
    (e : ∀ f : Module.Dual ℂ Raw, f Q = ∫ u : SU2, f (turn u⁻¹ P) ∂gaugeHaar) : Q ∈ polyDim n := by
  refine ⟨h,fun v => ?_⟩
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  rw [map_sub,sub_eq_zero,e f]
  have eq (u : SU2) : turn v (turn u⁻¹ P) = turn (v⁻¹*u)⁻¹ P := by
    rw [← AlgHom.comp_apply,turn_product,mul_inv_rev,inv_inv]
  change (f.comp (turn v).toLinearMap) Q = _
  rw [e]
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,eq]
  exact integral_mul_left_eq_self (μ := gaugeHaar) (fun u : SU2 => f (turn u⁻¹ P)) v⁻¹

theorem invariant_symbol (n : ℕ) :
    Low n ≤ LinearMap.range (symbol.toLinearMap.comp (polyDim n).subtype) := by
  intro x hx
  obtain ⟨P,hP,rfl⟩ := unrestricted n hx
  obtain ⟨Q,hQ,e⟩ := average_read P hP
  refine ⟨⟨Q,projection hQ e⟩,?_⟩
  change symbol Q = symbol P
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  rw [map_sub,sub_eq_zero]
  change (f.comp symbol.toLinearMap) Q = _
  rw [e]
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,fixed_symbol _ (n := n) hx]
  simp

#print axioms LinearJets.average_read
#print axioms LinearJets.projection
#print axioms LinearJets.invariant_symbol
end LinearJets
