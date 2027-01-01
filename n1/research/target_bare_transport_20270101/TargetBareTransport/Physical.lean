import TargetBareTransport.Words
import TargetReconstruction.Bare.Labels

/-! The mixed numerator in the original expectation, written without a choice of raw label space. -/

namespace TargetBareTransport
open TargetReconstruction Paper
open Filter
open scoped Topology
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}

abbrev Input := (Field → ℂ) × Bare

def evaluate (X : RawArray p N Z) (ι : Bare →ₗ[ℂ] X.R) : Input →ₗ[ℂ] X.R :=
  X.b.coprod ι

def replace (ref : (Field → ℂ) →ₗ[ℂ] Bare) : Input →ₗ[ℂ] Bare :=
  ref.coprod LinearMap.id

def entry {n : ℕ+} (Z₀ : Matrix Field Field ℂ) (mix₀ : Bare →ₗ[ℂ] Bare)
    (r : Input) (x : Lattice n) (U : GaugeField (n * 2)) : Grassmann n :=
  (∑ l, r.1 l • ∑ k, Z₀ l k • latticeField x U k) + bareField x U (mix₀ r.2)

def physical (d b : ℝ) (c : SU2 → ℝ) (n : ℕ+) (Z₀ : Matrix Field Field ℂ)
    (mix₀ : Bare →ₗ[ℂ] Bare) (w : Word Input) : ℂ :=
  expectation b c fun U => (w.map fun e => ∑ x : Lattice n, ((d / n : ℝ) : ℂ)^4 •
    (wrapped d true e.2 (position (d / n) x) • entry Z₀ mix₀ e.1 x U +
     wrapped d false e.2 (position (d / n) x) • gluinoParity (entry Z₀ mix₀ e.1 x U))).prod

theorem entry_eq (h : IsBare X mix ι) (m n : ℕ) (r : Input)
    (x : Lattice (N m n)) (U : GaugeField (N m n * 2)) :
    X.Φ m n (evaluate X ι r) x U = entry (Z m n) (mix m n) r x U := by
  rw [evaluate,LinearMap.coprod_apply,map_add,Pi.add_apply,Pi.add_apply,h.field,entry]
  rw [add_left_inj]
  conv_lhs => rw [BareLabels.basis_sum r.1]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,X.target]

theorem physical_eq (h : IsBare X mix ι) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (m n : ℕ) (w : Word Input) :
    X.value c β m n (words (evaluate X ι) w) =
      physical (p m) (β m n) c (N m n) (Z m n) (mix m n) w := by
  simp only [RawArray.value,physical,words,List.map_map,Function.comp_def,X.parity,entry_eq h]

theorem polynomials (h : IsBare X mix ι) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (m n : ℕ) (w : Word Bare) :
    X.value c β m n (words ι w) = bareValue (p m) (β m n) c (N m n) (mix m n) w := by
  simp only [RawArray.value,bareValue,words,List.map_map,Function.comp_def,X.parity,h.field]

end
end TargetBareTransport

#print axioms TargetBareTransport.Input
#print axioms TargetBareTransport.evaluate
#print axioms TargetBareTransport.replace
#print axioms TargetBareTransport.entry
#print axioms TargetBareTransport.physical
#print axioms TargetBareTransport.entry_eq
#print axioms TargetBareTransport.physical_eq
#print axioms TargetBareTransport.polynomials
