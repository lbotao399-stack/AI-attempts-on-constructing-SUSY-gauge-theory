import PrbBase

/-!
# Interpolating the commuting variables with coefficients in a possibly noncommutative algebra
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

variable {ι A : Type} [Ring A] [Algebra ℂ A]

abbrev TestPair (ι A : Type) := A × ((ι → ℂ) → A)

def combine (ρ : MvPolynomial ι ℂ →ₐ[ℂ] A) (p : MvPolynomial ι ℂ) (v : A) :
    TestPair ι A := (ρ p * v, fun f => MvPolynomial.eval f p • v)

def expansions (ρ : MvPolynomial ι ℂ →ₐ[ℂ] A) : Submodule ℂ (TestPair ι A) :=
  Submodule.span ℂ {z | ∃ p v, z = combine ρ p v}

variable {ρ : MvPolynomial ι ℂ →ₐ[ℂ] A}

theorem combine_mem (p : MvPolynomial ι ℂ) (v : A) : combine ρ p v ∈ expansions ρ :=
  Submodule.subset_span ⟨p,v,rfl⟩

theorem expands_const (v : A) : (v, fun _ : ι → ℂ => v) ∈ expansions ρ := by
  simpa [combine] using (combine_mem (ρ := ρ) 1 v)

theorem expands_mul (hc : ∀ p x, x * ρ p = ρ p * x)
    {x y : TestPair ι A} (hx : x ∈ expansions ρ) (hy : y ∈ expansions ρ) :
    x * y ∈ expansions ρ := by
  have h := Submodule.mul_mem_mul hx hy
  rw [expansions,Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_,⟨p,v,rfl⟩,_,⟨q,w,rfl⟩,rfl⟩
  refine ⟨p*q,v*w,?_⟩
  apply Prod.ext
  · change ρ p * v * (ρ q * w) = ρ (p*q) * (v*w)
    rw [map_mul,mul_assoc,← mul_assoc v,hc,mul_assoc,mul_assoc]
  · funext f
    change (MvPolynomial.eval f p • v) * (MvPolynomial.eval f q • w) =
      MvPolynomial.eval f (p*q) • (v*w)
    rw [map_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem sum_extension {κ : Type} (b : Basis κ ℂ A) (v : A)
    (s : Finset κ) (h : (b.repr v).support ⊆ s) : ∑ i ∈ s, b.repr v i • b i = v := by
  have a := b.linearCombination_repr v
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at a
  refine (Finset.sum_subset h ?_).symm.trans a
  intro i _ hi
  have z : b.repr v i = 0 := by simpa [Finsupp.mem_support_iff] using hi
  rw [z,zero_smul]

#print axioms LinearJets.TestPair
#print axioms LinearJets.combine
#print axioms LinearJets.expansions
#print axioms LinearJets.combine_mem
#print axioms LinearJets.expands_const
#print axioms LinearJets.expands_mul
#print axioms LinearJets.sum_extension
end LinearJets
