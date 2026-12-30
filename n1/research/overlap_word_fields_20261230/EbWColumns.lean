import EbWCauchy

/-! Construct the sesquilinear extension of each matrix of word entries. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate
open GoT GoT.Theory FieldReconstruction OsReflection InsertionEstimate
namespace WordEstimate
variable {T : Theory} {I : Type} {E : I → T.U.smooth} {K : Kernel T I}

def Tracks (E : I → T.U.smooth) (A : I → I → ℂ) (b : T.U.smooth → T.U.smooth → ℂ) : Prop :=
  ∀ {v w : T.U.smooth} {x y : ℕ → I →₀ ℂ}, Near E atTop x v → Near E atTop y w →
    Tendsto (fun n => form A (y n) (x n)) atTop (𝓝 (b v w))

theorem tracked (h : Core T (Submodule.span ℂ (Set.range E))) (p : FiniteBound E K)
    (V : T.L) (f : Test) :
    ∃ b : T.U.smooth → T.U.smooth → ℂ, Tracks E (K V f) b := by
  choose x hx using near_exists h
  choose b hb using fun v w => pair_limit p (hx v) (hx w) V f
  exact ⟨b,fun {v w _ _} i j => independent p (hx v) (hx w) i j V f (hb v w)⟩

theorem columns (h : Core T (Submodule.span ℂ (Set.range E))) (p : FiniteBound E K)
    (V : T.L) (f : Test) :
    ∃ b : T.U.smooth →ₗ[ℂ] T.U.smooth →ₛₗ[starRingEnd ℂ] ℂ,
      Tracks E (K V f) (fun v w => b v w) := by
  obtain ⟨b,hb⟩ := tracked h p V f
  choose x hx using near_exists h
  refine ⟨LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) b ?_ ?_ ?_ ?_,hb⟩
  · intro u v w
    have a := hb ((hx u).add (hx v)) (hx w)
    simp only [add_right] at a
    exact tendsto_nhds_unique a ((hb (hx u) (hx w)).add (hb (hx v) (hx w)))
  · intro c v w
    have a := hb ((hx v).smul c) (hx w)
    simp only [smul_right] at a
    exact tendsto_nhds_unique a ((hb (hx v) (hx w)).const_mul c)
  · intro v u w
    have a := hb (hx v) ((hx u).add (hx w))
    simp only [add_left] at a
    exact tendsto_nhds_unique a ((hb (hx v) (hx u)).add (hb (hx v) (hx w)))
  · intro c v w
    have a := hb (hx v) ((hx w).smul c)
    simp only [smul_left] at a
    exact tendsto_nhds_unique a ((hb (hx v) (hx w)).const_mul (conj c))

#print axioms WordEstimate.Tracks
#print axioms WordEstimate.tracked
#print axioms WordEstimate.columns
end WordEstimate
