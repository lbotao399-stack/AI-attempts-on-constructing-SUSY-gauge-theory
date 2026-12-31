import TargetReconstruction.Rotation.CircleKernel

/-! # Polarization and control of the spectral masses -/

namespace TargetReconstruction.Rotation
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate Real
noncomputable section
namespace Arc


variable {M : ℕ} {f g : ℝ → ℂ}

lemma Good.congr (hf : Good M f) (e : ∀ t : ℝ, |t| < 1 → f t = g t) : Good M g := by
  obtain ⟨F, C, ⟨ho, hc, hr, hd, he⟩, hb⟩ := hf
  exact ⟨F, C, ⟨ho, hc, hr, hd, fun t ht => (he t ht).trans (e t (by simpa [strip] using ht))⟩, hb⟩

lemma Good.mul (hf : Good M f) (a : ℂ) : Good M (fun t => a * f t) := by
  obtain ⟨F, C, ⟨ho, hc, hr, hd, he⟩, hb⟩ := hf
  refine ⟨fun z => a * F z, ‖a‖ * C, ⟨ho, hc, hr, by fun_prop, fun t ht => by simp [he t ht]⟩,
    fun z hz => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg _)

private lemma Good.add (hf : Good M f) (hg : Good M g) : Good M (fun t => f t + g t) := by
  obtain ⟨F, C, ⟨ho, hc, hr, hd, he⟩, hb⟩ := hf
  obtain ⟨G, D, ⟨_, _, _, hd', he'⟩, hb'⟩ := hg
  refine ⟨fun z => F z + G z, C + D, ⟨ho, hc, hr, hd.add hd',
    fun t ht => by simp [he t ht, he' t ht]⟩, fun z hz => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb z hz) (hb' z hz))

lemma good_sum {ι : Type} [Fintype ι] (g : ι → ℝ → ℂ) (h : ∀ i, Good M (g i)) :
    Good M (fun t => ∑ i, g i t) := by
  choose F C hp hb using h
  refine ⟨fun z => ∑ i, F i z, ∑ i, C i,
    ⟨strip_open _, strip_convex _, fun z hz => by simpa [strip] using hz, ?_, ?_⟩, ?_⟩
  · exact DifferentiableOn.fun_sum (fun i _ => (hp i).2.2.2.1)
  · intro t ht
    exact Finset.sum_congr rfl fun i _ => (hp i).2.2.2.2 t ht
  · intro z hz
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i z hz)

abbrev Pair := Fin 4 → Fin 4 → Fin 4 → Fin 4 → Space → ℂ
abbrev Idx := Fin 4 × Fin 4

variable {K : Pair}

def Growth (K : Pair) (M : ℕ) := ∀ i j, ∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 →
  ‖K i j i j (s • axis 3)‖ ≤ C / s ^ M

lemma growth (h : StressPair K) : ∃ M, Growth K M := by
  choose n C hb using h.growth
  let N := Finset.univ.sup (fun a : Idx => n a.1 a.2)
  refine ⟨N, fun i j => ⟨|C i j|, fun s hs hs' => ?_⟩⟩
  have hn : n i j ≤ N := Finset.le_sup (f := fun a : Idx => n a.1 a.2)
    (Finset.mem_univ (i,j))
  exact (hb i j s hs hs').trans (div_le_div₀ (abs_nonneg _) (le_abs_self _) (by positivity)
    (pow_le_pow_of_le_one hs.le hs' hn))

private def mix (a b : Idx) (z : ℂ) (i j : Fin 4) : ℂ :=
  (if i = a.1 then if j = a.2 then 1 else 0 else 0) +
    (if i = b.1 then if j = b.2 then z else 0 else 0)

private def entry (K : Pair) (a b : Idx) (x : Space) :=
  tensorSign a.1 a.2 * K a.1 a.2 b.1 b.2 x

private def quad (K : Pair) (a b : Idx) (z : ℂ) (x : Space) :=
  entry K a a x + z * entry K a b x + conj z * entry K b a x + conj z * z * entry K b b x

private lemma expand (K : Pair) (a b : Idx) (z : ℂ) (x : Space) :
    (∑ i, ∑ j, ∑ k, ∑ l, conj (mix a b z i j) * mix a b z k l * tensorSign i j * K i j k l x) =
      quad K a b z x := by
  have aux (i j : Fin 4) :
      (∑ k, ∑ l, conj (mix a b z i j) * mix a b z k l * tensorSign i j * K i j k l x) =
      conj (mix a b z i j) * (entry K (i,j) a x + z * entry K (i,j) b x) := by
    simp only [mix, mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, entry]
    ring
  simp_rw [aux]
  simp only [mix, map_add, apply_ite (conj : ℂ →+* ℂ), map_one, map_zero, add_mul, ite_mul,
    zero_mul, one_mul, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, quad, Prod.mk.eta]
  ring

private lemma measure (h : StressPair K) (a b : Idx) (z : ℂ) (s : ℝ) (hs : 0 < s) :
    ∃ m : Measure Space, IsFiniteMeasure m ∧ m (ConeAt 3)ᶜ = 0 ∧
      quad K a b z (s • axis 3) = (m.real Set.univ : ℂ) ∧
      ∀ x : Space, s ≤ x 3 → quad K a b z x = ∫ q, weight 3 (x 3 - s) x q ∂m := by
  obtain ⟨m, hm, hc, hv⟩ := h.spectral (mix a b z) s hs
  simp_rw [expand] at hv
  refine ⟨m, hm, hc, ?_, hv⟩
  have e : (s • axis 3) (3 : Fin 4) = s := by simp [axis]
  have w (q : Space) : weight 3 0 (s • axis 3) q = 1 := by
    simp [weight, axis]
  rw [hv _ e.ge, e, sub_self]
  simp [w, integral_const, Complex.real_smul]

private lemma diagonal (a : Idx) (x : Space) :
    (entry K a a x).re ≤ ‖K a.1 a.2 a.1 a.2 x‖ := by
  apply (re_le_norm _).trans
  simp [entry, tensorSign, apply_ite norm]

private lemma good_quad (h : StressPair K) (hg : Growth K M) {x i r d} (hx : Curve x 3 i r d)
    (a b : Idx) (z : ℂ) (hz : conj z * z = 1) :
    Good M (fun t => quad K a b z (x t)) := by
  obtain ⟨A, ha⟩ := hg a.1 a.2
  obtain ⟨B, hb⟩ := hg b.1 b.2
  apply good_transform hx (2*A + 2*B)
  intro s hs hs'
  obtain ⟨m, hm, hc, em, hv⟩ := measure h a b z s hs
  obtain ⟨n, _, _, en, _⟩ := measure h a b (-z) s hs
  refine ⟨m, hm, hc, ?_, fun t => hv (x t)⟩
  let y := s • axis 3
  have eq : (m.real Set.univ : ℂ) + n.real Set.univ = 2 * entry K a a y + 2 * entry K b b y := by
    rw [← em, ← en]
    unfold quad y
    rw [map_neg, neg_mul_neg, hz]
    ring
  have er := congrArg Complex.re eq
  simp only [add_re, ofReal_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at er
  rw [add_div, mul_div_assoc, mul_div_assoc]
  have ea := (diagonal (K := K) a y).trans (ha s hs hs')
  have eb := (diagonal (K := K) b y).trans (hb s hs hs')
  linarith [measureReal_nonneg (μ := n) (s := Set.univ)]

lemma good_pair (h : StressPair K) (hg : Growth K M) {x i r d} (hx : Curve x 3 i r d)
    (μ ν κ l : Fin 4) : Good M (fun t => K μ ν κ l (x t)) := by
  have q := good_quad h hg hx (μ,ν) (κ,l)
  have h₁ := q 1 (by simp)
  have h₂ := q (-1) (by simp)
  have h₃ := q I (by simp)
  have h₄ := q (-I) (by simp)
  apply (((h₁.add (h₂.mul (-1))).add ((h₃.add (h₄.mul (-1))).mul (-I))).mul
    (tensorSign μ ν / 4)).congr
  intro t _
  have e : tensorSign μ ν ^ 2 = 1 := by
    unfold tensorSign
    split_ifs <;> norm_num
  simp only [quad, entry, map_one, map_neg, conj_I]
  linear_combination K μ ν κ l (x t) * e +
    (-(tensorSign μ ν * tensorSign μ ν * K μ ν κ l (x t)) / 2 +
      tensorSign μ ν * tensorSign κ l * K κ l μ ν (x t) / 2) * I_sq

end Arc
end
end TargetReconstruction.Rotation
