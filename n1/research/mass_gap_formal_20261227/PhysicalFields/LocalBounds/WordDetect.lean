import LocalBounds.Continuum
/-! Testing both arguments on the cyclic vacuum words suffices even
for unbounded operators with a common-domain adjoint. -/
noncomputable section
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {φ : Fields m hookTests Λ} {C : Currents φ} {A B : Ops D}
    {r : ℝ}

def Compose.wordPair (φ : Fields m hookTests Λ) (A : Ops D)
    (u v : List (Λ × hookTests.compact)) : ℂ :=
  ⟪(φ.word u).act s.Ω,A.act ((φ.word v).act s.Ω)⟫_ℂ

theorem Compose.word_detects (cyclic : φ.HilbertCyclic) {x y : H}
    (h : ∀ w, ⟪φ.state w,x⟫_ℂ = ⟪φ.state w,y⟫_ℂ) : x = y := by
  apply ext_inner_left ℂ
  intro u
  let Z := {t : H | ⟪t,x⟫_ℂ = ⟪t,y⟫_ℂ}
  have hc : IsClosed Z :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  refine (show u ∈ Z from closure_minimal ?_ hc (cyclic u))
  intro t ht
  change ⟪t,x⟫_ℂ = ⟪t,y⟫_ℂ
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨w,rfl⟩ := ht
    exact h w
  | zero => rw [inner_zero_left,inner_zero_left]
  | add a b _ _ ha hb => rw [inner_add_left,inner_add_left,ha,hb]
  | smul z a _ ha => rw [inner_smul_left,inner_smul_left,ha]

theorem Compose.word_operator_ext (cyclic : φ.HilbertCyclic)
    (h : ∀ u v, wordPair φ A u v = wordPair φ B u v) : A = B := by
  have ket (w) : A.act ((φ.word w).act s.Ω) = B.act ((φ.word w).act s.Ω) :=
    Subtype.ext (word_detects cyclic fun u => h u w)
  have dag (y : D) : A.dagger.act y = B.dagger.act y := by
    apply Subtype.ext
    apply word_detects cyclic
    intro w
    change ⟪(φ.word w).act s.Ω,A.dagger.act y⟫_ℂ = ⟪(φ.word w).act s.Ω,B.dagger.act y⟫_ℂ
    rw [← A.pair,← B.pair,ket]
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change ⟪A.act x,y⟫_ℂ = ⟪B.act x,y⟫_ℂ
  rw [A.pair,B.pair,dag]

#print axioms XuGap.Compose.word_detects
#print axioms XuGap.Compose.word_operator_ext
end XuGap
