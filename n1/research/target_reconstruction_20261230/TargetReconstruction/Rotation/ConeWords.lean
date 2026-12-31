import TargetReconstruction.Rotation.ConeBump
import TargetReconstruction.Rotation.ConeDifferences

/-! # Translations of finite families of words -/

namespace TargetReconstruction.Rotation.Cone
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} {r : ℝ} {n : ℕ}

@[simp] lemma push_zero (w : Dots V) : pushed 0 w = w := by simp [pushed]

@[simp] lemma push_append (a : Space) (v w : Dots V) :
    pushed a (v ++ w) = pushed a v ++ pushed a w := List.map_append

@[simp] lemma push_push (a b : Space) (v : Dots V) :
    pushed a (pushed b v) = pushed (b+a) v := by simp [pushed,Function.comp_def,add_assoc]

lemma Good.push {w : Dots V} (h : Good r w) {a : Space} (ha : a 3 ≤ 0) :
    Good r (pushed a w) := by
  constructor
  · apply List.pairwise_map.mpr
    refine h.1.imp ?_
    intro i j l
    simp only [PiLp.add_apply]; linarith
  · intro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    simp only [PiLp.add_apply]; linarith [h.2 _ hd]

lemma good_iff (w : Dots V) : Good 0 w ↔ Below w := by simp [Good,Ordered,Below]

variable [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {D : Dots V → ℂ}

@[simp] lemma mirror_push (o : Ops V) (a : Space) (w : Dots V) :
    mirrored o (pushed a w) = pushed (flip a) (mirrored o w) := by
  simp [pushed,mirrored,List.map_reverse,Function.comp_def]

lemma ordered_pair (o : Ops V) {v w : Dots V} (a : Good r v) (b : Good r w) :
    Ordered r (mirrored o v ++ w) := by
  rw [Ordered,List.pairwise_append]
  refine ⟨?_,b.1,?_⟩
  · rw [mirrored,List.pairwise_reverse,List.pairwise_map]
    exact a.1.imp fun {i j} l => by simp; linarith
  · intro i hi j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hi)
    simp only [flip_time]; linarith [a.2 _ hk,b.2 _ hj]

def pair (o : Ops V) (D : Dots V → ℂ) (c : Fin n → ℂ) (w : Fin n → Dots V) (z : Space) :=
  ∑ i, ∑ j, conj (c i) * c j * D (mirrored o (w i) ++ pushed z (w j))

def kernel (o : Ops V) (D : Dots V → ℂ) (c : Fin n → ℂ) (w : Fin n → Dots V) (z : Space) :=
  pair o D c w (flip z)

structure Laws (o : Ops V) (r : ℝ) (D : Dots V → ℂ) : Prop where
  shift : ∀ w, Ordered r w → ∀ a, D (pushed a w) = D w
  pos : ∀ n (c : Fin n → ℂ) (w : Fin n → Dots V), (∀ i, Good r (w i)) →
    0 ≤ (pair o D c w 0).re

lemma entry (h : Laws o r D) {v w : Dots V} (hv : Good r v) (hw : Good r w)
    {a b z : Space} (ha : 0 ≤ a 3) (hb : z 3 ≤ b 3) :
    D (mirrored o (pushed (flip a) v) ++ pushed z (pushed (flip b) w)) =
      D (mirrored o v ++ pushed (flip (b - flip a) + z) w) := by
  have e := h.shift _ (ordered_pair o (hv.push (a := flip a) (by simp [ha]))
    (hw.push (a := flip b + z) (by simp; linarith))) (-a)
  rw [push_append,mirror_push,flip_flip,push_push,add_neg_cancel,push_zero,push_push] at e
  rw [mirror_push,flip_flip,push_push,flip_sub,flip_flip,show flip b - a + z = flip b + z + -a by abel]
  exact e.symm

def coeff {m : ℕ} (d : Fin m → ℂ) (c : Fin n → ℂ) (k : Fin (Fintype.card (Fin m × Fin n))) :=
  let i := (Fintype.equivFin (Fin m × Fin n)).symm k
  d i.1 * c i.2

def family {m : ℕ} (a : Fin m → Space) (w : Fin n → Dots V) (k : Fin (Fintype.card (Fin m × Fin n))) :=
  let i := (Fintype.equivFin (Fin m × Fin n)).symm k
  pushed (flip (a i.1)) (w i.2)

omit [AddCommGroup V] [Module ℂ V] in
lemma family_good {m : ℕ} {w : Fin n → Dots V} (hw : ∀ i, Good r (w i))
    {a : Fin m → Space} (ha : ∀ i, 0 ≤ a i 3) (k) : Good r (family a w k) := by
  unfold family
  exact (hw _).push (by simp [ha])

lemma flatten {m : ℕ} (h : Laws o r D) (c : Fin n → ℂ) {w : Fin n → Dots V}
    (hw : ∀ i, Good r (w i)) (d : Fin m → ℂ) (a : Fin m → Space) (ha : ∀ i, 0 ≤ a i 3)
    (z : Space) (hz : ∀ i, z 3 ≤ a i 3) :
    pair o D (coeff d c) (family a w) z = test (kernel o D c w) d a (flip z) := by
  let e := Fintype.equivFin (Fin m × Fin n)
  unfold pair
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  unfold test
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [kernel,pair,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [coeff,family,e,Equiv.symm_apply_apply,flip_add,flip_flip,map_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [entry h (hw k) (hw l) (ha i) (hz j)]
  ring

lemma positive (h : Laws o r D) (c : Fin n → ℂ) {w : Fin n → Dots V} (hw : ∀ i, Good r (w i))
    (m : ℕ) (d : Fin m → ℂ) (a : Fin m → Space) (ha : ∀ i, 0 ≤ a i 3) :
    0 ≤ (∑ i, ∑ j, conj (d i) * d j * kernel o D c w (a j - flip (a i))).re := by
  have p := h.pos _ (coeff d c) _ (family_good hw ha)
  rw [flatten h c hw d a ha 0 ha] at p
  simpa only [test,flip_zero,add_zero] using p

lemma double_test (h : Laws o r D) (c : Fin n → ℂ) {w : Fin n → Dots V}
    (hw : ∀ i, Good r (w i)) {t : ℝ} (_ht : 0 < t)
    (m : ℕ) (d : Fin m → ℂ) (a : Fin m → Space) (ha : ∀ i, t ≤ a i 3)
    (b : Fin 3 → Space) (hb : ∀ i, -t ≤ b i 3) :
    0 ≤ (∑ i, ∑ j, conj (![1,-2,1] i : ℂ) * ![1,-2,1] j *
      test (kernel o D c w) d a (b j - flip (b i))).re := by
  let e := Fintype.equivFin (Fin 3 × Fin m)
  have h' : ∀ i, 0 ≤ (a (e.symm i).2 + b (e.symm i).1) 3 := by
    intro i; simp; linarith [ha (e.symm i).2,hb (e.symm i).1]
  have q := positive h c hw _ (coeff ![1,-2,1] d) _ h'
  convert q using 2
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [test,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [coeff,e,Equiv.symm_apply_apply,map_mul,flip_add]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [show a l + b j - (flip (a k) + flip (b i)) = a l - flip (a k) + (b j - flip (b i)) by abel]
  ring

end
end TargetReconstruction.Rotation.Cone
