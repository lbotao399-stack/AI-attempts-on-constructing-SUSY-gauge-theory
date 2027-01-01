import TargetFree.PanelReading

/-! A fixed determinant with exactly 26 two-point rows. The same back test also detects every nonconstant combination. -/

namespace TargetFree
open TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

open Filter
open scoped Topology

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
variable {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare}

variable {F G : Tests} {u : Panel → Bare} {A : Matrix Labels Labels ℂ}

theorem pure_test (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref)
    (sep : ∀ i j, Separated (F i) (G j)) (j : GroupIndex) (u : Panel → Bare)
    (hl : LinearIndependent ℂ (fun l : Index => fun i : Panel =>
      W [(ι (u i),F i.1),(X.b (unit l),G j)])) :
    ∃ q : Index → Panel, Function.Injective q ∧
      test p N c β mix ref φ ψ (pureSlots sep u j ∘ q) := by
  let t (i : Panel) (l : Index) := W [(ι (u i),F i.1),(X.b (unit l),G j)]
  have ht : Function.Injective (Matrix.of t).mulVec := Matrix.mulVec_injective_iff.mpr hl
  obtain ⟨q,hq,d⟩ := TargetLabelMotion.select t fun _ _ e => ht (funext e)
  exact ⟨q,hq,(test_iff h hc hp hS hW mono hn _).mpr d⟩

def distinguishes (W : Word X.R → ℂ) (ι : Bare →ₗ[ℂ] X.R)
    (F : Tests) (u : Panel → Bare) (g : Test) : Prop :=
  ∀ a : Index → ℂ, (∀ i, W [(ι (u i),F i.1),(X.b (expand a),g)] =
    W [(ι (u i),F i.1)] * W [(X.b (expand a),g)]) ↔ a = 0

theorem simultaneous (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref)
    (sep : ∀ i j, Separated (F i) (G j))
    {a b : Panel → ℂ}
    (hu : IsUnit (subtracted W ι F G u (change (columns ref spinPair) A) a b)) :
    IsUnit A ∧ ∃ j : GroupIndex, distinguishes (X := X) W ι F u (G j) ∧
      ∃ q : Index → Panel, Function.Injective q ∧
        test p N c β mix ref φ ψ (pureSlots sep u j ∘ q) := by
  obtain ⟨j,raw,cent⟩ := a_block hu
  obtain ⟨hl,ha⟩ := restore (A := A) hc hp hS hW mono hn (bareRows W ι sep u j) raw
  let Q := connectedRows W ι sep u j
  have li := (restore (A := A) hc hp hS hW mono hn Q cent).1
  refine ⟨ha,j,?_,pure_test h hc hp hS hW mono hn sep j u hl⟩
  intro t
  conv_lhs => enter [i]; rw [← sub_eq_zero]
  exact sum_detects (v := fun l : Index => unit l)
    (Q.comp ((projection hc hp hS hW).comp X.b)) li t

end
end TargetFree

#print axioms TargetFree.pure_test
#print axioms TargetFree.distinguishes
#print axioms TargetFree.simultaneous
