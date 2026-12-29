import ExteriorRead.Measured

/-! One finite witness for each history. The number of height
cells can change with the history, including at eigenvalue ties. -/
namespace ExteriorRead
open Matrix

/-- All entries and norms here use a *single* output and the
original massive vacuum. The finite exterior data and frame
equalities are identified in columns.md and filtered.md. -/
structure OnDraw (m d R n o x y : ℝ) where
  slots : ℕ
  fine : ℕ
  heights : ℕ
  exterior : ℕ
  reads : ℕ
  V : Matrix (Fin exterior) (Fin slots) ℂ
  B : Matrix (Fin slots) (Fin fine) ℂ
  K : Matrix (Fin fine) (Fin fine) ℂ
  J : Matrix (Fin fine) (Fin fine) ℂ
  ξ : EuclideanSpace ℂ (Fin exterior)
  L : Paired (Fin slots) ξ
  F : Frame (Fin heights) (Fin fine) R
  G : Frame (Fin heights) (Fin fine) R
  u : Fin heights → Fin slots → ℂ
  v : Fin heights → Fin slots → ℂ
  b : Fin heights → Fin heights → ℂ
  P : EuclideanSpace ℂ (Fin exterior) →ₗ[ℂ] EuclideanSpace ℂ (Fin reads)
  dimension : d = slots
  contractive : ∀ t, ‖P t‖ ≤ ‖t‖
  occupied : ‖P ξ‖ ≤ o
  uncut : ‖ξ‖ = n
  positive : 0 < n
  realPart : K + Kᴴ = (2 * (m : ℂ)) • (K * Kᴴ)
  charge : J * Jᴴ = 1
  split : Split V (V*(B*K*Bᴴ)) slots ‖ξ‖ o
  evaluation : L.Evaluation F G u v m
  first : ∀ i, ‖L.bare (u i) ξ‖ = ‖col (V*(B*K*J)) F i‖
  second : ∀ j, ‖L.bare (v j) ξ‖ = ‖col (V*(B*K*J)) G j‖
  off : ∀ i j, i ≠ j → b i j = 0
  direct : ∀ i, m * ‖b i i‖ ≤ F.r i * G.r i
  one_read : x = single (V*(B*K*J)) F
  two_read : y = two L u v b P

theorem draw_prices {m d R n o x y : ℝ} (D : OnDraw m d R n o x y)
    (hm : 0 ≤ m) (hr : 0 ≤ R) :
    0 ≤ n ∧ 0 ≤ o ∧ m*x^2 ≤ 2*d*R^2*n*o ∧ m*y ≤ (3*d+1)*R^2*o := by
  have ho := (norm_nonneg _).trans D.occupied
  have hn : 0 < ‖D.ξ‖ := D.uncut.symm ▸ D.positive
  refine ⟨D.positive.le, ho, ?_, ?_⟩
  · have h := on_single D.V D.B D.K D.J D.F hm D.realPart D.charge D.split
      (Nat.cast_nonneg _) hn.le ho
    rwa [← D.one_read, D.uncut, ← D.dimension] at h
  · have h := on_pair D.V D.B D.K D.J D.L D.F D.G D.u D.v D.b D.P D.contractive hn
      D.occupied hr hr hm D.realPart D.charge (by rw [Fintype.card_fin]; exact D.split)
      D.evaluation D.first D.second D.off D.direct
    rwa [← D.two_read, Fintype.card_fin, ← D.dimension, ← sq] at h

end ExteriorRead

#print axioms ExteriorRead.OnDraw
#print axioms ExteriorRead.draw_prices
