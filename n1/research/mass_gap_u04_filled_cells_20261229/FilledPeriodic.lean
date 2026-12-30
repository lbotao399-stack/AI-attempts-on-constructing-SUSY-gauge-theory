import XuGap.FilledOrigin

/-!
# A shell that reaches a periodic copy of an original support

The integer period translations are chosen separately for each
candidate. Wraparound does not introduce a multiplicity of copies.
-/

noncomputable section
open GoT LatticeDag.BoundsSplit
namespace XuGap.Filled

theorem grid_range {H : ℕ} {j : Fin 4 → ℤ} (hj : j ∈ grid H) (μ : Fin 4) :
    -(H:ℤ) ≤ j μ ∧ j μ < H := by
  simp only [grid,box,Fintype.mem_piFinset,Finset.mem_Ico] at hj
  have h := hj μ
  omega

theorem unique_period {H : ℕ} {x y t s : ℤ}
    (hx : -(H:ℤ) ≤ x ∧ x < H) (hy : -(H:ℤ) ≤ y ∧ y < H)
    (he : x + 2*H*t = y + 2*H*s) : x = y := by
  rcases lt_trichotomy t s with h | h | h
  · have e := mul_le_mul_of_nonneg_left (show t+1 ≤ s by omega)
      (show 0 ≤ 2*(H:ℤ) by positivity)
    linarith
  · rw [h] at he
    exact add_right_cancel he
  · have e := mul_le_mul_of_nonneg_left (show s+1 ≤ t by omega)
      (show 0 ≤ 2*(H:ℤ) by positivity)
    linarith

theorem periodic_codes {J : Type} {H R n g p : ℕ} {ℓ δ : ℝ}
    (z : Fin 4 → ℝ) (c : J → Fin 4 → ℤ) (a : J → Fin g) (b : J → Finset (Fin p))
    (hl : 0 < ℓ) (hd : 0 ≤ δ) (hc : ∀ i, c i ∈ grid H)
    (h : ∀ i, ∃ x ∈ cell ℓ δ (c i), ∃ t : Fin 4 → ℤ,
      ∀ μ, |x μ + ℓ * (2*H) * t μ - z μ| ≤ ℓ * (R*(1+n):ℕ))
    (hi : Function.Injective fun i => (c i,a i,b i)) :
    Nonempty (J ↪ BoxCode (width R) g p n) := by
  choose x hx t ht using h
  let j : J → Fin 4 → ℤ := fun i μ => c i μ + 2*H*t i μ
  apply arbitrary_origin (ℓ := ℓ) z j a b hl hd
  · intro i
    let y : E4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm
      (fun μ => x i μ + ℓ * (2*H) * t i μ)
    refine ⟨y,?_,ht i⟩
    intro μ
    obtain ⟨hu,hv⟩ := hx i μ
    have e : y μ = x i μ + ℓ * (2*H) * t i μ := rfl
    rw [e]
    unfold j
    push_cast
    constructor <;> linarith
  · intro u v he
    have hj : j u = j v := congrArg Prod.fst he
    have hk : c u = c v := funext fun μ =>
      unique_period (t := t u μ) (s := t v μ) (grid_range (hc u) μ)
        (grid_range (hc v) μ) (congrFun hj μ)
    have ht : (a u,b u) = (a v,b v) := congrArg Prod.snd he
    apply hi
    exact Prod.ext hk ht

#print axioms XuGap.Filled.grid_range
#print axioms XuGap.Filled.unique_period
#print axioms XuGap.Filled.periodic_codes

end XuGap.Filled
