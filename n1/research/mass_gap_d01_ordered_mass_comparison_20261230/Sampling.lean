import OrderedMass.Family

/-! Polynomiality after integration, using only finitely many real samples. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Polynomial MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℝ → Ω → ℂ}

def represents (p : ℂ[X]) (F : ℝ → ℂ) : Prop := ∀ t : ℝ, p.eval (t : ℂ) = F t

theorem rigid {p q : ℂ[X]} {F : ℝ → ℂ} (hp : represents p F) (hq : represents q F) :
    p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
  rintro _ ⟨t,rfl⟩
  exact (hp t).trans (hq t).symm

def nodes (d : ℕ) := Finset.range (d+1)

def sample (d : ℕ) (r : ℕ → ℂ) : ℂ[X] :=
  Lagrange.interpolate (nodes d) Nat.cast r

theorem sample_eval (d : ℕ) (r : ℕ → ℂ) (t : ℂ) :
    (sample d r).eval t =
      ∑ k ∈ nodes d, r k * (Lagrange.basis (nodes d) (Nat.cast : ℕ → ℂ) k).eval t := by
  simp only [sample, Lagrange.interpolate_apply, eval_finset_sum, eval_mul, eval_C]

theorem sample_eq {p : ℂ[X]} {d : ℕ} (hd : p.natDegree ≤ d)
    {F : ℝ → ℂ} (hp : represents p F) :
    p = sample d (fun k => F k) := by
  apply Lagrange.eq_interpolate_of_eval_eq _ (Nat.cast_injective (R := ℂ)).injOn
  · apply lt_of_le_of_lt degree_le_natDegree
    rw [nodes, Finset.card_range]
    exact_mod_cast Nat.lt_succ_of_le hd
  · intro i _
    simpa only [Complex.ofReal_natCast] using hp i

theorem quadrature (hf : family f) (hi : ∀ t, Integrable (f t) μ) :
    ∃ p : ℂ[X], represents p (fun t => ∫ x, f t x ∂μ) := by
  obtain ⟨d,h⟩ := hf
  refine ⟨sample d fun k => ∫ x, f k x ∂μ, ?_⟩
  intro t
  let b := fun i => (Lagrange.basis (nodes d) (Nat.cast : ℕ → ℂ) i).eval (t : ℂ)
  have expansion : f t = fun x => ∑ i ∈ nodes d, f i x * b i := by
    funext x
    obtain ⟨p,hp,ep⟩ := h x
    have r : represents p (fun s => f s x) := ep
    rw [← ep t, sample_eq hp r, sample_eval]
  change (sample d _).eval (t:ℂ) = ∫ x, f t x ∂μ
  rw [expansion, sample_eval, integral_finset_sum (f := fun i x => f (i:ℕ) x * b i)
    (nodes d) (fun i _ => (hi i).mul_const (b i))]
  exact Finset.sum_congr rfl fun i _ => (integral_mul_const (b i) (f i)).symm

#print axioms OrderedMass.represents
#print axioms OrderedMass.rigid
#print axioms OrderedMass.nodes
#print axioms OrderedMass.sample
#print axioms OrderedMass.sample_eval
#print axioms OrderedMass.sample_eq
#print axioms OrderedMass.quadrature

end OrderedMass
end
