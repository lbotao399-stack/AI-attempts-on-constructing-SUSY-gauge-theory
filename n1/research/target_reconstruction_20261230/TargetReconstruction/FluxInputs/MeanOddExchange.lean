import TargetReconstruction.FluxInputs.MeanOddLattice
import TargetReconstruction.WardInputs.OperatorWords
import TargetReconstruction.Identities.Words

namespace TargetReconstruction.Flux.MeanOdd
open Paper SectorIdentity
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {k l : ℕ} {u v : V} {f g : Test}

/-- Spacelike separation of supports is symmetric. -/
theorem Apart.symm (h : Apart f g) : Apart g f := by
  intro y hy x hx
  have e : lorentzForm (y-x) (y-x) = lorentzForm (x-y) (x-y) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring
  rw [e]
  exact h x hx y hy

/-- Conjugation does not enlarge the support of the first test. -/
theorem Apart.conj (h : Apart f g) : Apart (conjugateTest f) g := by
  intro x hx
  apply h x
  refine closure_mono (s := Function.support (conjugateTest f)) ?_ hx
  intro y hy e
  apply hy
  change starRingEnd ℂ (f y) = 0
  rw [e, map_zero]

/-- This average represents the adjoint field by a label of definite parity. -/
def dual (o : Ops V) (u : V) :=
  (2 : ℂ)⁻¹ • (o.star u + o.par (o.star (o.par u)))

/-- Conjugating the adjoint identity by the central rotation leaves the field unchanged. -/
theorem dual_field (W : Wightman o T) (u : V) (f : Test) :
    T.field (dual o u) (conjugateTest f) = T.field (o.star u) (conjugateTest f) := by
  apply LinearMap.ext
  intro ψ
  let L := W.labelMap (conjugateTest f) ψ
  have h : L (o.par (o.star (o.par u))) = L (o.star u) := by
    apply ext_inner_left ℂ
    intro χ
    exact (Ward.Operator.par_adj W u f (conjugateTest f) (fun _ => rfl) χ ψ).symm.trans
      (W.adjoint u f _ χ ψ (fun _ => rfl))
  change L (dual o u) = L (o.star u)
  rw [dual, map_smul, map_add, h, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

/-- The representative commutes with parity on the label space. -/
theorem dual_par (o : Ops V) (u : V) : o.par (dual o u) = dual o (o.par u) := by
  unfold dual
  rw [map_smul, map_add, Algebra.par_twice, Algebra.par_twice, add_comm]

omit [AddCommGroup V] [Module ℂ V] in
/-- A field picking up one scalar at each crossing picks up their product on a word. -/
theorem through (T : Theory V) (A : Module.End ℂ T.domain) (v : Fin k → V)
    (g : Fin k → Test) (e : Fin k → ℂ)
    (h : ∀ i ψ, A (T.field (v i) (g i) ψ) = e i • T.field (v i) (g i) (A ψ))
    (ψ : T.domain) :
    A (T.word (List.ofFn fun i => (v i,g i)) ψ) =
      (∏ i, e i) • T.word (List.ofFn fun i => (v i,g i)) (A ψ) := by
  induction k with
  | zero => simp [Theory.word]
  | succ k ih =>
    rw [List.ofFn_succ, Fin.prod_univ_succ]
    let w := List.ofFn fun i : Fin k => (v i.succ,g i.succ)
    change A (T.field (v 0) (g 0) (T.word w ψ)) =
      _ • T.field (v 0) (g 0) (T.word w (A ψ))
    rw [h, show A (T.word w ψ) = _ from ih (fun i => v i.succ) (fun i => g i.succ)
      (fun i => e i.succ) (fun i => h i.succ), map_smul, mul_smul]

def Graded (o : Ops V) (v : Fin k → V) (e : Fin k → ℂ) : Prop :=
  ∀ i, (e i = 1 ∨ e i = -1) ∧ o.par (v i) = e i • v i

/-- An adjoint letter crossing an odd word contributes the parity of its original label. -/
theorem letter (W : Wightman o T) {z : ℂ}
    (hu : (z = 1 ∨ z = -1) ∧ o.par u = z • u)
    {v : Fin k → V} {g : Fin k → Test} {e : Fin k → ℂ} (hv : Graded o v e)
    (he : ∏ i, e i = -1) (h : ∀ i, Apart f (g i)) (ψ : T.domain) :
    T.field (o.star u) (conjugateTest f) (T.word (List.ofFn fun i => (v i,g i)) ψ) =
      z • T.word (List.ofFn fun i => (v i,g i)) (T.field (o.star u) (conjugateTest f) ψ) := by
  rw [← dual_field W]
  rcases hu with ⟨rfl | rfl, hu⟩
  · rw [one_smul] at hu
    have hd : o.par (dual o u) = dual o u := by rw [dual_par,hu]
    have ht := through T (T.field (dual o u) (conjugateTest f)) v g (fun _ => 1)
      (fun i χ => by rw [one_smul]; exact W.local_even _ _ _ _ (h i).conj hd χ) ψ
    simpa only [Finset.prod_const_one] using ht
  · rw [neg_one_smul] at hu
    have hd : o.par (dual o u) = -dual o u := by
      rw [dual_par,hu]
      simp [dual,add_comm]
    rw [← he]
    apply through T _ v g e
    intro i χ
    obtain ⟨hi,hi'⟩ := hv i
    rcases hi with hi | hi
    · rw [hi,one_smul] at hi' ⊢
      exact (W.local_even _ _ _ _ (h i).conj.symm hi' χ).symm
    · rw [hi,neg_one_smul] at hi' ⊢
      exact W.local_odd _ _ _ _ (h i).conj hd hi' χ

omit [AddCommGroup V] [Module ℂ V] in
/-- A word acts linearly on scalar multiples in the common domain. -/
theorem word_smul (T : Theory V) (w : Word V) (z : ℂ) (ψ : T.domain) :
    T.word w (z • ψ) = z • T.word w ψ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change T.field a.1 a.2 (T.word w (z • ψ)) = z • T.field a.1 a.2 (T.word w ψ)
    rw [ih,map_smul]

/-- The reversed adjoint picks up its total parity when crossing an odd word. -/
theorem exchange (W : Wightman o T)
    {v : Fin k → V} {g : Fin k → Test} {e : Fin k → ℂ} (hv : Graded o v e)
    (he : ∏ i, e i = -1) {u : Fin l → V} {f : Fin l → Test} {d : Fin l → ℂ}
    (hu : Graded o u d) (h : ∀ i j, Apart (f i) (g j)) (ψ : T.domain) :
    T.word (dagger o (List.ofFn fun i => (u i,f i)))
      (T.word (List.ofFn fun j => (v j,g j)) ψ) =
    (∏ i, d i) • T.word (List.ofFn fun j => (v j,g j))
      (T.word (dagger o (List.ofFn fun i => (u i,f i))) ψ) := by
  induction l generalizing ψ with
  | zero => simp [dagger,Theory.word]
  | succ l ih =>
    rw [List.ofFn_succ (f := fun i => (u i,f i)), dagger, append_word, append_word,
      Fin.prod_univ_succ, mul_smul]
    let A := T.field (o.star (u 0)) (conjugateTest (f 0))
    have hl := letter W (hu 0) hv he (h 0) ψ
    change T.word [(o.star (u 0),conjugateTest (f 0))] (T.word (List.ofFn fun j => (v j,g j)) ψ) = _ at hl
    rw [hl, word_smul]
    exact congrArg (fun χ : T.domain => d 0 • χ)
      (ih (u := fun i => u i.succ) (f := fun i => f i.succ) (d := fun i => d i.succ)
        (fun i => hu i.succ) (fun i => h i.succ) (A ψ))

/-- The two mixed inner products cancel for an odd word at distant sites. -/
theorem mixed (W : Wightman o T) {v : Fin k → V} {e : Fin k → ℂ} (hv : Graded o v e)
    (he : ∏ i, e i = -1) {ρ : ℝ} {f : Fin k → Test}
    (hf : ∀ i, ∀ x ∈ tsupport (f i), ‖x‖ ≤ ρ) {n : ℕ} {a b : Site n}
    (hab : Far ρ a b) (Ω : T.domain) :
    ⟪T.word (moved v f (center a)) Ω, T.word (moved v f (center b)) Ω⟫_ℂ +
    ⟪T.word (dagger o (moved v f (center b))) Ω, T.word (dagger o (moved v f (center a))) Ω⟫_ℂ = 0 := by
  have hx : T.word (dagger o (moved v f (center a))) (T.word (moved v f (center b)) Ω) =
      (-1 : ℂ) • T.word (moved v f (center b)) (T.word (dagger o (moved v f (center a))) Ω) := by
    rw [← he]
    exact exchange W hv he hv (fun i j => separated hab (hf i) (hf j)) Ω
  have hy (w : Word V) (χ : T.domain) :
      ⟪T.word (dagger o w) Ω, χ⟫_ℂ = ⟪Ω, T.word w χ⟫_ℂ := by
    simpa only [inner_conj_symm] using congrArg (conj : ℂ → ℂ) (adjoint_word W w χ Ω).symm
  rw [adjoint_word W, hy, hx, neg_one_smul, inner_neg_right, neg_add_cancel]

end
end TargetReconstruction.Flux.MeanOdd
