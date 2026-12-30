import QntPair
import QntInput

/-!
# Passing the twisted inequality through both limits before using the ring expansion
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit
namespace ReconstructedSectors
variable {T : Theory}

open LatticeGap.Xi LatticeDag.Xi

variable {P : Programme}

theorem iter_lower {a : ℕ → ℕ → ℂ} {z : ℂ} {c : ℝ}
    (h : IterLim a z) (u : ∀ᶠ i in atTop, ∀ᶠ N in atTop, c ≤ (a i N).re) : c ≤ z.re := by
  obtain ⟨v,b,d⟩ := h
  refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp d) ?_
  filter_upwards [b,u] with i f g
  exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp f) g

theorem calibrated_unique {X : Auxiliary P} {s : Selection P.R} {c : ℝ}
    (h : Calibrated X s c) {S S' ξ ξ'}
    (a : LatticeGap.RingAt (P.limit s).T S ξ) (b : LatticeGap.RingAt (P.limit s).T S' ξ') :
    ξ = ξ' := by
  obtain ⟨_,_,_,_,_,_,r⟩ := h
  exact mul_right_cancel₀ X.f_int (mul_right_cancel₀ X.g_int ((r S ξ a).symm.trans (r S' ξ' b)))

theorem calibrated_ne {X : Auxiliary P} {s : Selection P.R} {c : ℝ}
    (p : 0 < c) (h : Calibrated X s c) {S ξ}
    (a : LatticeGap.RingAt (P.limit s).T S ξ) : ξ ≠ 0 := by
  obtain ⟨_,z,_,_,b,v,r⟩ := h
  rintro rfl
  rw [r S 0 a] at v
  simp at v
  exact not_le_of_gt p v

theorem pair_lower : PairClaim := by
  intro P X t b p h e
  obtain ⟨c,hc,u⟩ := pairLower_of_leaves b
  obtain ⟨V,k,r⟩ := h
  refine ⟨c,hc,?_⟩
  intro s a l o
  obtain ⟨z,y⟩ := r s a
  obtain ⟨q,m,plainFn,torusFn,d,hq,hm,v,j,w,pr,hd,td,co⟩ := p s a
  let L := (P.limit s).T.φ
  refine ⟨V,z,k,y,torusFn [(L,X.f),(L,X.g)],?_,?_⟩
  · have t1 := w.smul [] [(z • L,X.g)] L z X.f X.sep
    have t2 := w.smul [(L,X.f)] [] L z X.g X.sep
    have i := j [(V,X.f),(V,X.g)] X.sep
    simp only [List.nil_append,List.singleton_append] at t1 t2
    simp only [List.map_cons,List.map_nil,← pair_of_exact k,y] at i
    have eq : torusFn [(z • L,X.f),(z • L,X.g)] = z * (z * torusFn [(L,X.f),(L,X.g)]) := by
      rw [t1,t2]
    rw [← eq]
    refine iter_lower i ?_
    filter_upwards [(s.hp.comp hq).tendsto_atTop.eventually u] with i v
    exact (s.hc.comp hm).tendsto_atTop.eventually v
  · intro S ξ hξ
    obtain ⟨ch,u⟩ := e s a
    have vac := u q m plainFn hq hm v
    have pair := Pair.twoPointIsXi _ l o plainFn (euclideanOf t s hq hm v) vac.centered S ξ hξ
    exact auxiliary _ l o plainFn torusFn ch X.d d X.d_pos hd td vac w pr co ξ pair X.f X.g X.sep

#print axioms ReconstructedSectors.iter_lower
#print axioms ReconstructedSectors.calibrated_unique
#print axioms ReconstructedSectors.calibrated_ne
#print axioms ReconstructedSectors.pair_lower
end ReconstructedSectors
