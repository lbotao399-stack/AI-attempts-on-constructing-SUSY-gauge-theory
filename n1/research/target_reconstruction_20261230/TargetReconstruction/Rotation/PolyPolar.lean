import TargetReconstruction.Rotation.PolyHol

/-! # Positivity and polarization after continuation -/

namespace TargetReconstruction.Rotation.Poly
open MeasureTheory Complex Filter Paper
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section


abbrev Pair := Fin 4 × Fin 4
abbrev Kern := Fin 4 → Fin 4 → Fin 4 → Fin 4 → Space → ℂ

def entry (K : Kern) (i j : Pair) (x : Space) :=
  tensorSign i.1 i.2 * K i.1 i.2 j.1 j.2 x

lemma sign_norm (μ ν : Fin 4) : ‖tensorSign μ ν‖ = 1 := by
  unfold tensorSign
  split_ifs <;> simp

def form (c : Pair → ℂ) (A : Pair → Pair → ℂ) := ∑ i, ∑ j, conj (c i) * c j * A i j
def basis (a : Pair) (i : Pair) : ℂ := if i = a then 1 else 0

lemma spectral {K : Kern} (hk : StressPair K) (c : Pair → ℂ) :
    ∃ m : Measure Space, IsFiniteMeasure m ∧ Spec (fun x => form c (fun i j => entry K i j x)) m := by
  obtain ⟨m,hf,hc,h⟩ := hk.spectral (fun μ ν => c (μ,ν)) (1/2) (by norm_num)
  refine ⟨m,hf,hc,fun x hx => ?_⟩
  simpa [form,Fintype.sum_prod_type,entry,mul_assoc] using h x hx

lemma diagonal {K : Kern} (hk : StressPair K) (a : Pair) :
    ∃ m : Measure Space, IsFiniteMeasure m ∧ Spec (entry K a a) m := by
  simpa [form,basis,ite_mul,mul_ite] using spectral hk (basis a)

private lemma expand (A : Pair → Pair → ℂ) (a b : Pair) (z : ℂ) :
    form (fun i => basis a i + z * basis b i) A =
      A a a + z * A a b + conj z * A b a + conj z * z * A b b := by
  simp [form,basis,add_mul,mul_add,Finset.sum_add_distrib,ite_mul,mul_ite,mul_assoc,apply_ite (starRingEnd ℂ)]
  ring

private lemma polar (A : Pair → Pair → ℂ)
    (pos : ∀ c, ∃ y : ℝ, 0 ≤ y ∧ form c A = y)
    {B : ℝ} (bd : ∀ a, ‖A a a‖ ≤ B) (a b : Pair) : ‖A a b‖ ≤ 2 * B := by
  have k (z : ℂ) : ∃ y : ℝ, 0 ≤ y ∧
      A a a + z * A a b + conj z * A b a + conj z * z * A b b = y := by
    rw [← expand]
    apply pos
  obtain ⟨u,hu,e1⟩ := k 1
  obtain ⟨v,hv,e2⟩ := k (-1)
  obtain ⟨w,hw,e3⟩ := k I
  obtain ⟨y,hy,e4⟩ := k (-I)
  simp only [map_one,map_neg,conj_I,neg_neg,neg_mul,mul_neg, I_mul_I,one_mul] at e1 e2 e3 e4
  have h1 : (u:ℂ) + v = 2*(A a a + A b b) := by rw [← e1,← e2]; ring
  have h2 : (w:ℂ) + y = 2*(A a a + A b b) := by rw [← e3,← e4]; ring
  have h3 : (4:ℂ) * A a b = (u-v) - I*(w-y) := by
    rw [← e1,← e2,← e3,← e4]
    linear_combination 2 * A a b * I_sq - 2 * A b a * I_sq
  have aux (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
      (e : (s:ℂ) + t = 2*(A a a + A b b)) : ‖(s:ℂ) - t‖ ≤ 4*B := by
    have l := congrArg norm e
    rw [← ofReal_add,norm_real,Real.norm_of_nonneg (add_nonneg hs ht),norm_mul,norm_ofNat] at l
    apply (norm_sub_le _ _).trans
    rw [norm_real,norm_real, Real.norm_of_nonneg hs,Real.norm_of_nonneg ht]
    linarith [norm_add_le (A a a) (A b b),bd a,bd b]
  have H := norm_sub_le ((u:ℂ)-v) (I*(w-y))
  rw [← h3,norm_mul,norm_ofNat,norm_mul,norm_I] at H
  linarith [aux u v hu hv h1,aux w y hw hy h2]

lemma matrix_bound {K : Kern} (hk : StressPair K) {r η : ℝ} (hr : 2 ≤ r) (hη : 0 ≤ η)
    (h : Real.exp η ≤ r) {e : Dir} (he : ‖e‖ = 1) {P : Pair → Pair → MP}
    (hp : ∀ a b, On (entry K a b) r (P a b)) {B : ℝ}
    (bd : ∀ a, ‖at' (P a a) (tubePoint η e)‖ ≤ B) (a b : Pair) :
    ‖at' (P a b) (tubePoint η e)‖ ≤ 2 * B := by
  apply polar (fun i j => at' (P i j) (tubePoint η e)) _ bd a b
  intro c
  obtain ⟨m,hm,hs⟩ := spectral hk c
  let Q : MP := ∑ i, ∑ j, MvPolynomial.C (conj (c i) * c j) * P i j
  have ev (z) : at' Q z = form c (fun i j => at' (P i j) z) := by simp [Q,at',form]
  have hQ : On (fun x => form c (fun i j => entry K i j x)) r Q := by
    intro x hx
    rw [ev]
    simp_rw [fun i j => hp i j x hx]
  refine ⟨∫ q, kernel r η e q ∂m,integral_nonneg (fun q => (Real.exp_pos _).le),?_⟩
  rw [← ev]
  exact continuation hs hQ hr hη h he

