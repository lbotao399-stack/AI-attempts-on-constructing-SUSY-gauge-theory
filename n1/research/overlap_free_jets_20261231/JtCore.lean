import RnkProbe

/-!
# Linear free jets and the filtration of invariant polynomials
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

abbrev VectorField := R4 → Fin 3 → ℂ

def flat (ds : List (Fin 4)) (v : VectorField) : VectorField :=
  ds.foldr (fun μ f => partialD μ f) v

def curl (Φ : Smooth) (ρ σ : Fin 4) : VectorField :=
  fun x => partialD ρ (Φ.pot σ) x - partialD σ (Φ.pot ρ) x

def leading (Φ : Smooth) : Factor → Smooth.Grassmann Φ.size
  | (.curv ds ρ σ, a) => algebraMap ℂ _ (flat ds (curl Φ ρ σ) 0 a)
  | (.gluino ds α, a) => ExteriorAlgebra.ι ℂ fun k => flat ds (Φ.ψ k α) 0 a

def linValue (Φ : Smooth) : Raw →ₐ[ℂ] Smooth.Grassmann Φ.size :=
  FreeAlgebra.lift ℂ (leading Φ)

def symbolNull (n : ℕ) : Submodule ℂ (polyDim n) :=
  ⨅ Φ : {Φ : Smooth // Φ.Free}, LinearMap.ker ((linValue Φ.1).toLinearMap ∘ₗ (polyDim n).subtype)

def dilate (t : ℂ) : Raw →ₐ[ℂ] Raw :=
  FreeAlgebra.lift ℂ fun p => t • FreeAlgebra.ι ℂ p

theorem dilate_factor (t : ℂ) (p : Factor) :
    dilate t (FreeAlgebra.ι ℂ p) = t • FreeAlgebra.ι ℂ p :=
  FreeAlgebra.lift_ι_apply _ _

theorem dilate_word (t : ℂ) (w : List Factor) :
    dilate t (LatticeGap.word w) = t ^ w.length • LatticeGap.word w := by
  induction w with
  | nil => simp [LatticeGap.word]
  | cons x xs ih =>
    simp only [LatticeGap.word,List.map_cons,List.prod_cons,map_mul,dilate_factor,List.length_cons] at *
    rw [ih,smul_mul_assoc,mul_smul_comm,smul_smul,pow_succ']

theorem dilate_turn (t : ℂ) (u : XuGap.ActualSU2HaarU01.SU2) :
    (dilate t).comp (turn u) = (turn u).comp (dilate t) := by
  apply FreeAlgebra.hom_ext
  funext p
  simp only [Function.comp_apply,AlgHom.comp_apply,dilate_factor,turn,FreeAlgebra.lift_ι_apply,map_sum,map_smul,
    dilate_factor,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem dilate_invariant (t : ℂ) {n : ℕ} {P : Raw} (h : P ∈ polyDim n) :
    dilate t P ∈ polyDim n := by
  change P ∈ rawDim n ∧ ∀ u, turn u P = P at h
  refine ⟨?_, fun u => ?_⟩
  · refine Submodule.span_induction (p := fun p _ => dilate t p ∈ rawDim n) ?_ ?_ ?_ ?_ h.1
    · rintro x ⟨l,hne,hw,rfl⟩
      rw [dilate_word]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,hne,hw,rfl⟩)
    · change dilate t 0 ∈ rawDim n; rw [map_zero]; exact zero_mem _
    · intro x y _ _ a b; change dilate t (x + y) ∈ rawDim n; rw [map_add]; exact add_mem a b
    · intro a x _ q; change dilate t (a • x) ∈ rawDim n; rw [map_smul]; exact Submodule.smul_mem _ _ q
  · have q := DFunLike.congr_fun (dilate_turn t u) P
    simpa only [AlgHom.comp_apply,h.2 u] using q.symm

def shrink (n : ℕ) (t : ℂ) : Module.End ℂ (polyDim n) :=
  ((dilate t).toLinearMap.comp (polyDim n).subtype).codRestrict (polyDim n)
    fun P => dilate_invariant _ P.2

#print axioms LinearJets.VectorField
#print axioms LinearJets.flat
#print axioms LinearJets.curl
#print axioms LinearJets.leading
#print axioms LinearJets.linValue
#print axioms LinearJets.symbolNull
#print axioms LinearJets.dilate
#print axioms LinearJets.dilate_factor
#print axioms LinearJets.dilate_word
#print axioms LinearJets.dilate_turn
#print axioms LinearJets.dilate_invariant
#print axioms LinearJets.shrink
end LinearJets
