import Paper.Wilson
import Paper.OverlapBound

/-! # The actual support of the Wilson measure

Use the closure of the nonzero locus. Each plaquette estimate survives on
the boundary, where the weight itself may vanish. -/

namespace Paper.Wilson
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {U V : GaugeField (N*2)}

/-- At the two-link spacing the error is at most 1/125 on the entire closed support. -/
theorem support_plaquettes (hc : IsCutoff c) (h : U ∈ tsupport (wilsonWeight β c)) :
    ∀ x i j, i ≠ j → ‖adjoint (plaquette (fermionLinks U) x i j)-1‖ ≤ 1/125 := by
  have small : ∀ x i j, i ≠ j → size (plaquette U x i j) ≤ 1/1000 := by
    intro x i j hij
    have closed : IsClosed {V : GaugeField (N*2) | size (plaquette V x i j) ≤ 1/1000} :=
      isClosed_le ((continuous_subtype_val.comp (plaquette_continuous x i j)).sub
        continuous_const).norm continuous_const
    exact closure_minimal (fun W hw => wilson_small hc hw x i j hij) closed h
  intro x i j hij
  have p := loop_size U small x hij
  have a := adjoint_near (plaquette (fermionLinks U) x i j)
  change _ ≤ 2*size _ at a
  linarith

/-- Uniform gap, chiral identity and exponential decay for each choice of cuts. -/
theorem support_overlap (hc : IsCutoff c) (h : U ∈ tsupport (wilsonWeight β c))
    (cut : Lattice N) :
    (hermitianWilson cut (fermionLinks U)).IsHermitian ∧
    ‖hermitianWilson cut (fermionLinks U)‖ ≤ 13 ∧
    (hermitianWilson cut (fermionLinks U) ^ 2 - (19/25:ℝ) • 1).PosSemidef ∧
    (let D := overlap cut (fermionLinks U)
     onSpin gammaFive * D + D * onSpin gammaFive = 2 • (D * onSpin gammaFive * D)) ∧
    ∀ p q, ‖overlap cut (fermionLinks U) p q‖ ≤
      2600/19*(6381/6400:ℝ)^(distance p.1 q.1/2) := by
  have s := support_plaquettes hc h
  have r : Regular (fermionLinks U) := fun x i j hij => (s x i j hij).trans (by norm_num)
  obtain ⟨a,b,_,d,_⟩ := step02 cut (fermionLinks U) r
  refine ⟨a,b,?_,d,Overlap.decay cut s⟩
  rw [show (19/25:ℝ) = 1-30*(1/125) by norm_num]
  exact wilson_gap cut (fermionLinks U) (by norm_num) s

/-- Agreement of the two consecutive fine links along each internal gluino edge
controls the response, with no condition on links outside that set. -/
theorem support_change (hc : IsCutoff c) (h : U ∈ tsupport (wilsonWeight β c))
    (h' : V ∈ tsupport (wilsonWeight β c)) (cut : Lattice N)
    (p q : Component N) (k : ℕ)
    (agree : ∀ (x : Lattice N) i, distance p.1 x ≤ 2*k-1 →
      distance p.1 (x+unitStep i) ≤ 2*k-1 →
      U (fineSite x,i) = V (fineSite x,i) ∧
      U (fineSite x+unitStep i,i) = V (fineSite x+unitStep i,i)) :
    ‖overlap cut (fermionLinks U) p q - overlap cut (fermionLinks V) p q‖ ≤
      5200/19*(6381/6400:ℝ)^k := by
  apply Overlap.change_outside cut (support_plaquettes hc h) (support_plaquettes hc h') p q k
  intro x i hx hy
  obtain ⟨e,f⟩ := agree x i hx hy
  simp only [fermionLinks,e,f]

end Paper.Wilson
