import PrbPoly

/-!
# The values of a polynomial expansion determine its central specialization
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

variable {ι A : Type} [Ring A] [Algebra ℂ A]

variable {ρ : MvPolynomial ι ℂ →ₐ[ℂ] A}

theorem coordinates {κ : Type} (b : Basis κ ℂ A) {x : TestPair ι A} (hx : x ∈ expansions ρ) :
    ∃ (s : Finset κ) (p : κ → MvPolynomial ι ℂ),
      (∀ f i, b.repr (x.2 f) i = MvPolynomial.eval f (p i)) ∧
      ∀ t : Finset κ, s ⊆ t → x.1 = ∑ i ∈ t, ρ (p i) * b i := by
  classical
  unfold expansions at hx
  induction hx using Submodule.span_induction with
  | mem z h =>
    obtain ⟨p,v,rfl⟩ := h
    refine ⟨(b.repr v).support,fun i => p * MvPolynomial.C (b.repr v i),?_,?_⟩
    · intro f i
      simp [combine]
    · intro t ht
      change ρ p * v = _
      conv_lhs => rw [← sum_extension b v t ht]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, mul_assoc,show ρ (MvPolynomial.C (b.repr v i)) = _ from ρ.commutes (b.repr v i),
        Algebra.smul_def]
  | zero =>
    refine ⟨∅,0,?_,?_⟩ <;> simp
  | add u v _ _ hu hv =>
    obtain ⟨s,p,a,e⟩ := hu
    obtain ⟨t,q,c,g⟩ := hv
    refine ⟨s ∪ t,fun i => p i + q i,?_,?_⟩
    · intro f i
      simp only [Prod.snd_add,Pi.add_apply,map_add,Finsupp.add_apply,a,c]
    · intro r h
      have hs := (Finset.union_subset_iff.mp h)
      simp only [Prod.fst_add,e r hs.1,g r hs.2,map_add,add_mul,Finset.sum_add_distrib]
  | smul z u _ hu =>
    obtain ⟨s,p,a,e⟩ := hu
    refine ⟨s,fun i => MvPolynomial.C z * p i,?_,?_⟩
    · intro f i
      simp [a]
    · intro r h
      change z • u.1 = _
      rw [e r h,Finset.smul_sum]
      simp only [map_mul,
        show ρ (MvPolynomial.C z) = _ from ρ.commutes z,Algebra.smul_def,mul_assoc]

theorem interpolate {x : TestPair ι A} (hx : x ∈ expansions ρ)
    (z : ∀ f, x.2 f = 0) : x.1 = 0 := by
  obtain ⟨s,p,h,e⟩ := coordinates (Module.Free.chooseBasis ℂ A) hx
  have a (i) : p i = 0 := by
    apply MvPolynomial.funext
    intro f
    rw [← h,z,map_zero,map_zero];rfl
  rw [e s (by rfl)]
  simp [a]

#print axioms LinearJets.coordinates
#print axioms LinearJets.interpolate
end LinearJets
