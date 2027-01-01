import TargetGenerationPolynomials.Native

/-! Identity of the complete matrices at every lattice size. There is no limit exchange and no new normalization. -/

namespace TargetGenerationPolynomials
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetGenerationWords TargetGenerationSeeds
open TargetBareDifferences (Seeds code family family_path)
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}
variable {F : Seeds} {A : ℕ → Set V} {M : Submodule ℂ V} {L : Bare →ₗ[ℂ] V}
  {s : V →ₗ[ℂ] TargetBareDifferences.Pair} {D' : Fin 4 → V →ₗ[ℂ] V}
open TargetBareClover (reference project maps project_range project_idem)
open TargetLabelMotion (Index reduce remainder)

open TargetBareTransport (words)
open TargetBareClover (mixtures)
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate
variable {G : ℕ → Set Bare} {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ}
theorem full (h : IsBare X mix ι) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (z : SumOf Bare) (m n : ℕ) :
    matrix p N c β mix z m n = rawForm X id (X.value c β m n) (push ι z) := by
  have len : z.length = (push ι z).length := by simp [push]
  unfold matrix rawForm
  refine Fintype.sum_equiv (finCongr len) _ _ fun i => ?_
  refine Fintype.sum_equiv (finCongr len) _ _ fun j => ?_
  rw [← TargetBareTransport.polynomials h,pair_in_array h]
  simp only [push,List.get_eq_getElem,List.getElem_map]
  rfl

theorem probe_eq (h : IsBare X mix ι) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (z : SumOf Bare) :
    probe p N c β mix φ ψ z = finiteGram X c β φ ψ id (push ι z) := by
  funext m n
  rw [probe,full h,finiteGram]

theorem code_matrix (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (F : Seeds)
    (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (z : SumOf Bare) (m n : ℕ) :
    matrix p N c β (mixtures F) z m n =
    matrix p N c β (family p N F) (push (code []) z) m n := by
  have v (w : Word Bare) :
      bareValue (p m) (β m n) c (N m n) (family p N F m n) (words (code []) w) =
      bareValue (p m) (β m n) c (N m n) (mixtures F m n) w := by
    simp only [bareValue,words,List.map_map,Function.comp_def,family_path]
    rfl
  have e (u w : Word Bare) : words (code []) (pair u w) =
      pair (words (code []) u) (words (code []) w) := by
    have j (x : Bare) : maps.j (code [] x) = code [] (maps.j x) :=
      ((maps.reflected _ _).mp (TargetBareSeeds.reflected_seed ((maps.reflected x _).mpr rfl))).symm
    simp [pair,words,List.map_reverse,Function.comp_def,j]
  have len : z.length = (push (code []) z).length := by simp [push]
  unfold matrix
  refine Fintype.sum_equiv (finCongr len) _ _ fun i => ?_
  refine Fintype.sum_equiv (finCongr len) _ _ fun j => ?_
  rw [← v,e]
  simp only [push,List.get_eq_getElem,List.getElem_map]
  rfl

end
end TargetGenerationPolynomials

#print axioms TargetGenerationPolynomials.full
#print axioms TargetGenerationPolynomials.probe_eq
#print axioms TargetGenerationPolynomials.code_matrix
