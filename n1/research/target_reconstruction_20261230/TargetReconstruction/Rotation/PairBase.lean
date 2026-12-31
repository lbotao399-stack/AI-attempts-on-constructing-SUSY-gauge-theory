import TargetReconstruction.Rotation.Rate

/-! # Single insertions and their spectral measures -/

namespace TargetReconstruction.Rotation.Pair
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}

lemma inj {x y : Space} (h : x ≠ y) : Function.Injective ![x,y] := by
  intro i j e
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm h]

lemma shift (ha : RightAngles o G) (u v : V) {x y : Space} (h : x ≠ y) :
    G 2 ![x,y] ![u,v] = G 2 ![x-y,0] ![u,v] := by
  have e : (fun i => ![x,y] i + -y) = ![x-y,0] := by
    funext i; fin_cases i <;> simp [sub_eq_add_neg]
  rw [← e, ha.translation _ _ _ _ (inj h)]

@[simp] lemma time (x : Space) : flip x 3 = -x 3 := by
  simp [flip]; ring

lemma spatial (x : Space) {i : Fin 4} (hi : i ≠ 3) : flip x i = x i := by
  simp [flip, hi]

@[simp] lemma ax (t : ℝ) : (t • axis 3) 3 = t := by
  simp [axis]

lemma ax' (t : ℝ) {i : Fin 4} (hi : i ≠ 3) : (t • axis 3) i = 0 := by
  simp [axis, hi]

lemma cone_ae {m : Measure Space} (hm : m (ConeAt 3)ᶜ = 0) :
    ∀ᵐ q ∂m, q ∈ ConeAt 3 := ae_iff.mpr hm

lemma cone_coord {q : Space} (h : q ∈ ConeAt 3) (i : Fin 4) : |q i| ≤ q 3 := by
  by_cases hi : i = 3
  · rw [hi, abs_of_nonneg h.1]
  have a := (Finset.single_le_sum (f := fun j => q j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)).trans h.2
  exact le_of_sq_le_sq (by rwa [sq_abs]) h.1

lemma wn (t : ℝ) (x q : Space) : ‖weight 3 t x q‖ = Real.exp (-(t * q 3)) := by
  simp [weight, Complex.norm_exp]

lemma wb {t : ℝ} (ht : 0 ≤ t) (x : Space) {q : Space} (hq : q ∈ ConeAt 3) :
    ‖weight 3 t x q‖ ≤ 1 := by
  rw [wn, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg ht hq.1)

lemma wi {m : Measure Space} [IsFiniteMeasure m] (hm : m (ConeAt 3)ᶜ = 0)
    {t : ℝ} (ht : 0 ≤ t) (x : Space) : Integrable (weight 3 t x) m :=
  (integrable_const (1 : ℝ)).mono' (by unfold weight; fun_prop)
    ((cone_ae hm).mono fun _ h => wb ht x h)

def Spectral (f : Space → ℂ) (s : ℝ) : Prop :=
  ∃ m : Measure Space, IsFiniteMeasure m ∧ m (ConeAt 3)ᶜ = 0 ∧
    ∀ x : Space, s ≤ x 3 → f x = ∫ q, weight 3 (x 3 - s) x q ∂m

private lemma reverse_measure {m : Measure Space} [IsFiniteMeasure m]
    (hm : m (ConeAt 3)ᶜ = 0) (f : Space → ℂ) (s : ℝ)
    (hf : ∀ x : Space, s ≤ x 3 → f x = ∫ q, weight 3 (x 3 - s) (-x) q ∂m) :
    Spectral f s := by
  let r : Space → Space := fun x => -flip x
  have hr : Measurable r := by unfold r flip; fun_prop
  have e (q : Space) : r q 3 = q 3 := by simp [r]
  have d (q : Space) {i : Fin 4} (hi : i ≠ 3) : r q i = -q i := by
    simp [r, spatial q hi]
  refine ⟨m.map r, inferInstance, ?_, ?_⟩
  · have mc : MeasurableSet (ConeAt 3) := by
      unfold ConeAt
      rw [Set.setOf_and]
      apply MeasurableSet.inter <;> apply measurableSet_le <;> fun_prop
    apply (ae_iff (p := fun q => q ∈ ConeAt 3)).mp
    apply (ae_map_iff (p := fun q => q ∈ ConeAt 3) hr.aemeasurable mc).mpr
    filter_upwards [cone_ae hm] with q hq
    refine ⟨by rw [e]; exact hq.1, ?_⟩
    rw [e, Finset.sum_congr (s₂ := Finset.univ.erase (3 : Fin 4))
      (g := fun i => q i ^ 2) rfl (fun i hi => by rw [d q (Finset.mem_erase.mp hi).1, neg_sq])]
    exact hq.2
  intro x hx
  rw [hf x hx, integral_map hr.aemeasurable (by unfold weight; fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [weight, e]
  congr 4
  apply Finset.sum_congr rfl
  intro i hi
  simp [d q (Finset.mem_erase.mp hi).1]

def kernel (o : Ops V) (G : Points V) (v w : V) (x : Space) : ℂ :=
  G 2 ![x,0] ![o.star v,w]

lemma single (h : PointSpectral) (ha : RightAngles o G) (hc : EuclideanCone o G)
    (v : V) {s : ℝ} (hs : 0 < s) : Spectral (kernel o G v v) s := by
  let p := (-s/2) • axis 3
  obtain ⟨m,hm,hm',e⟩ := h V o G ha hc 1 (fun _ => 1) (fun _ => [(v,p)])
    (by simp [Below, p]; linarith)
  apply reverse_measure hm'
  intro x hx
  let a := -(flip x) - s • axis 3
  have atime : a 3 = x 3 - s := by simp [a]
  have ha' := e a (by rw [atime]; linarith)
  simp only [dotForm, Fin.sum_univ_one, map_one, one_mul, mirrored, pushed,
    List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append] at ha'
  have dt : flip p - (p + flip a) = x := by
    ext i
    by_cases hi : i = 3
    · simp [hi, atime, p]; ring
    simp [spatial _ hi, a, p, ax' _ hi]
  have ne : flip p ≠ p + flip a := sub_ne_zero.mp (by
    rw [dt]; intro he; rw [he] at hx; simp at hx; linarith)
  have dots_eq : dots G [(o.star v,flip p),(v,p + flip a)] =
      G 2 ![flip p,p + flip a] ![o.star v,v] := by
    unfold dots
    congr 2 <;> funext i <;> fin_cases i <;> rfl
  rw [dots_eq, shift ha _ _ ne, dt, atime] at ha'
  refine ha'.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have eq : ∑ i ∈ Finset.univ.erase (3 : Fin 4), a i * q i =
      ∑ i ∈ Finset.univ.erase (3 : Fin 4), (-x) i * q i := by
    apply Finset.sum_congr rfl
    intro i hi
    have d := (Finset.mem_erase.mp hi).1
    simp [a, spatial _ d, ax' _ d]
  rw [weight, weight, eq]

end
end TargetReconstruction.Rotation.Pair
