import SignedRows.ResolvedScale
import SignedRows.SolvedPrices
import SignedRows.PhysicalEnds

/-! Read back the actual internal, particle and hole matrices on the original projected space, including the rightmost hole projector. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths Matrix
variable {Ω F G J : Type} [Fintype F] [Fintype G] [Fintype J]
  [DecidableEq F] [DecidableEq G] [DecidableEq J] {α c R : ℝ}
  {V : Transfer Ω F G J} {T : Ω → Matrix J J ℂ}
  {Q : Ω → Matrix (F ⊕ G) J ℂ}

variable {X : Paths Ω α (F ⊕ G) J} {B : Paths Ω α F F} {AF : Paths Ω α J F}
    {AG : Paths Ω α J G} {t : J → ℝ}

structure scaledInputs (V : Transfer Ω F G J) (T : Ω → Matrix J J ℂ) (t : J → ℝ)
    (R c : ℝ) (B : Paths Ω α F F) (AF : Paths Ω α J F) (AG : Paths Ω α J G) : Prop where
  graph : B.both c
  fine : weighted AF.price t (fun _ => 1) (c*R)
  coarse : weighted AG.price t (fun _ => R^4) c
  eqB : ∀ x, B.read x = V.B x
  eqF : ∀ x, AF.read x = T x * V.AF x
  eqG : ∀ x, AG.read x = T x * V.AG x

theorem restored_matrices (ha : 0 ≤ α) (p : 0 < R)
    (inv : Resolves V.projection (scaledMap V T R) X.read)
    (a : scaledInputs V T t R c B AF AG) :
    (∀ x, ((B.mul (X.upper.scale (R:ℂ))).mul AF).read x = V.internal (restored T R X.read) x) ∧
    (∀ x, (X.lower.mul AF).read x = V.particleEnd (restored T R X.read) x) ∧
    (∀ x, ((B.mul (X.upper.scale (R:ℂ))).mul AG).read x = V.holeEnd (restored T R X.read) x) := by
  have f (x : Ω) : X.upper.read x = (X.read x).toRows₁ := rfl
  have g (x : Ω) : X.lower.read x = (X.read x).toRows₂ := rfl
  have k := restore_resolves p inv
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [Transfer.internal,restored,(fine_components R _ _).1]
    simp only [Paths.mul_read _ _ ha,Paths.scale_read _ _ ha,f,a.eqB,a.eqF,Matrix.mul_assoc]
  · intro x
    rw [Transfer.particleEnd,restored,(fine_components R _ _).2]
    simp only [Paths.mul_read _ _ ha,g,a.eqF,Matrix.mul_assoc]
  · intro x
    rw [(k.ends x).2.1,restored,(fine_components R _ _).1]
    simp only [Paths.mul_read _ _ ha,Paths.scale_read _ _ ha,f,a.eqB,a.eqG,Matrix.mul_assoc]

theorem restored_ends (ha : 0 ≤ α) (p : 0 < R) (dc : 1 ≤ c)
    (inv : Resolves V.projection (scaledMap V T R) X.read)
    (a : scaledInputs V T t R c B AF AG)
    (hh : weighted X.price (Sum.elim (fun _ => 1) (fun _ => R^4)) t (2*c))
    (sq : relativeBoth X.price (Sum.elim (fun _ => 1) (fun _ => R^4)) t (4*c^2/R^2)) :
    squareEnds α (2*c^3/R^3) (2*c^3*R^5) (4*c^4) V (restored T R X.read) := by
  obtain ⟨pc,pf⟩ := particle_caps hh p dc a.fine
  obtain ⟨hf,hc⟩ := hole_caps hh p dc a.graph a.coarse
  obtain ⟨i,j,g⟩ := restored_matrices ha p inv a
  exact ⟨⟨_,internal_caps sq p dc a.graph a.fine,i⟩,⟨_,pc,pf,j⟩,⟨_,hf,hc,g⟩⟩

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.scaledInputs
#print axioms XuGap.SignedRows.restored_matrices
#print axioms XuGap.SignedRows.restored_ends
