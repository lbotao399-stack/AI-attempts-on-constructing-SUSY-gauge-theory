import Recon.Proof.Rotations
import Recon.Proof.WordSpace
import Recon.Stmt.Poincare

/-! # Motions of the letters of a word

`smeared_moved`: a motion of the test functions is a motion of the points of the correlation function. `gram_letters`: the scalar product of two moved
words is one correlation function of moved letters. The letters of the reflected word have the reflected motion. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

namespace Motion

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

open WordSpaceForm

variable {S : Schwinger Label} {G : Points Label} {o : Ops Label}

/-- Points in the supports of an ordered word are different. -/
theorem inj_of_mem {n : ℕ} {f : Fin n → Test} (t : TimeOrdered f) {x : Fin n → E4} (s : ∀ j, x j ∈ tsupport (f j)) : Function.Injective x := by
  intro i j e
  by_contra ne
  rcases lt_or_gt_of_ne ne with l | l
  · have := t.2 _ _ l _ (s i) _ (s j); rw [e] at this; exact lt_irrefl _ this
  · have := t.2 _ _ l _ (s j) _ (s i); rw [e] at this; exact lt_irrefl _ this

theorem mem_of_prod {n : ℕ} {f : Fin n → Test} {x : Fin n → E4} (z : ∏ j, f j (x j) ≠ 0) (j) : x j ∈ tsupport (f j) :=
  subset_tsupport _ (Finset.prod_ne_zero_iff.mp z j (Finset.mem_univ j))

/-- The motion of the functions is a motion of the points. -/
theorem smeared_moved (h : PointClauses S G o) {n : ℕ} (W : Fin n → Label) {f f' : Fin n → Test} (t : TimeOrdered f') (R : Fin n → E4 ≃ₗᵢ[ℝ] E4)
    (y : Fin n → E4) (e : ∀ j x, f' j (R j x + y j) = f j x) : S n W f' = ∫ x : Fin n → E4, G n (fun j => R j (x j) + y j) W * ∏ j, f j (x j) := by
  rw [h.kernel n W f' t]
  have m (j) : MeasurePreserving (fun x : E4 => R j x + y j) volume volume :=
    (measurePreserving_add_right volume (y j)).comp (R j).measurePreserving
  have mp : MeasurePreserving (fun (x : Fin n → E4) j => R j (x j) + y j) volume volume := volume_preserving_pi m
  have me : MeasurableEmbedding (fun (x : Fin n → E4) j => R j (x j) + y j) :=
    (Homeomorph.piCongrRight fun j => (R j).toHomeomorph.trans (Homeomorph.addRight (y j))).measurableEmbedding
  rw [← mp.integral_comp me]
  simp only [e]

/-! ## The reflected motion -/

theorem euc_flip (x : E4) : euc (FieldNodes.flip x) = -(euc x)ᴴ := by
  rw [Plane.euc_entries, Plane.euc_entries]
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;> simp [FieldNodes.flip, e0] <;> ring

theorem flip_add (x y : E4) : FieldNodes.flip (x + y) = FieldNodes.flip x + FieldNodes.flip y := map_add flipL x y

theorem cj_twice (A : SL2) : cj (cj A) = A := by
  ext i j; exact conj_conj (A.1 i j)

theorem cj_mem {A : SL2} (h : A.1 ∈ unitaryGroup (Fin 2) ℂ) : (cj A).1 ∈ unitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_unitaryGroup_iff.mpr ?_
  have := congrArg (fun M : M2 => M.map (starRingEnd ℂ)) (Matrix.mem_unitaryGroup_iff.mp h)
  simp only [Matrix.map_mul] at this
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at this
  exact this

/-- The reflected function has the reflected motion. -/
theorem refl_move {A B : SL2} {y : E4} {p q : Test} (h : ∀ x x', euc x' = A.1 * euc x * B.1ᵀ → q (x' + y) = p x) (x x' : E4)
    (e : euc x' = (cj B).1 * euc x * (cj A).1ᵀ) : refl q (x' + FieldNodes.flip y) = refl p x := by
  rw [refl_apply, refl_apply, flip_add, FieldNodes.flip_flip, h (FieldNodes.flip x)]
  have a : ((cj A).1ᵀ)ᴴ = A.1 := by ext i j; exact conj_conj (A.1 i j)
  have b : ((cj B).1)ᴴ = B.1ᵀ := by ext i j; exact conj_conj (B.1 j i)
  rw [euc_flip, euc_flip, e, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, a, b, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-! ## The scalar product of moved words -/

/-- A motion of points: two matrices and a translation. -/
abbrev Mv := SL2 × SL2 × E4

/-- The first `k` letters have the motion `a`, the others the motion `b`. -/
def two {X : Type} (k : ℕ) (a b : X) (j : ℕ) : X := if j < k then a else b

/-- `K.cls L'` and `K.cls F'` are moved words. Their scalar product is a correlation function of moved letters. -/
theorem gram_letters (ax : Axioms S G o) (K : Space S o) {A B A' B' : SL2} {y y' : E4} {L L' F F' : Wd Label} (h : Rigid o A B y L L')
    (h' : Rigid o A' B' y' F F') (pL : Positive L') (pF : Positive F') :
    let m (j : Fin (rw' o L ++ F).length) : Mv := two L.length (cj B, cj A, FieldNodes.flip y) (A', B', y') j
    ∃ f' : Fin (rw' o L ++ F).length → Test, TimeOrdered f' ∧
      (∀ j x x', euc x' = (m j).1.1 * euc x * (m j).2.1.1ᵀ → f' j (x' + (m j).2.2) = ((rw' o L ++ F).get j).2 x) ∧
      ⟪K.cls L', K.cls F'⟫_ℂ = S _ (fun j => o.rot ((m j).1, (m j).2.1) ((rw' o L ++ F).get j).1) f' := by
  intro m
  obtain ⟨l1, h1⟩ := List.forall₂_iff_get.mp h
  obtain ⟨l2, h2⟩ := List.forall₂_iff_get.mp h'
  simp only [List.get_eq_getElem] at h1 h2
  have len : (rw' o L ++ F).length = (rw' o L' ++ F').length := by simp [rw', l1, l2]
  have od := ordered_append o pL pF
  have t := timeOrdered od
  have key (j : Fin (rw' o L ++ F).length) :
      (∀ x x', euc x' = (m j).1.1 * euc x * (m j).2.1.1ᵀ → ((rw' o L' ++ F').get (j.cast len)).2 (x' + (m j).2.2) = ((rw' o L ++ F).get j).2 x) ∧
      ((rw' o L' ++ F').get (j.cast len)).1 - o.rot ((m j).1, (m j).2.1) ((rw' o L ++ F).get j).1 ∈ null G := by
    have r1 : (rw' o L).length = L.length := by simp [rw']
    have r2 : (rw' o L').length = L.length := by simp [rw', l1]
    have jl : j.val < L.length + F.length := j.2.trans_eq (by rw [List.length_append, r1])
    simp only [List.get_eq_getElem, Fin.coe_cast]
    by_cases c : j.val < L.length
    · have mj : m j = (cj B, cj A, FieldNodes.flip y) := if_pos c
      rw [mj, List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      simp only [rw', List.getElem_reverse, List.getElem_map, List.length_map, ← l1]
      obtain ⟨a, b⟩ := h1 (L.length - 1 - j) (by omega) (by omega)
      refine ⟨refl_move b, ?_⟩
      rw [a]
      exact ax.rot.star_rot A B (cj B) (cj A) rfl rfl _
    · have mj : m j = (A', B', y') := if_neg c
      rw [mj, List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [r1, r2]
      obtain ⟨a, b⟩ := h2 (j - L.length) (by omega) (by omega)
      exact ⟨b, by rw [a, sub_self]; exact zero_mem _⟩
  have t' : TimeOrdered fun j : Fin (rw' o L ++ F).length => ((rw' o L' ++ F').get (j.cast len)).2 :=
    ⟨fun j => t.1 _, fun i j ij => t.2 _ _ ij⟩
  refine ⟨_, t', fun j => (key j).1, ?_⟩
  rw [K.inner_cls L' _ F' pL pF (reflected o L'), val_length _ len]
  exact smeared_congr ax.points _ _ t' fun j => (key j).2

end Motion

end Recon
