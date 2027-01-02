import AxisExtension
import CollisionLattice

/-! # Correcting a tempered extension along all four spacetime axes -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 16000
namespace Paper.Occupied
open Filter
open scoped Topology SchwartzMap
noncomputable section
variable {k : ℕ}

/-- Translating a compact separated test preserves both restrictions. -/
theorem separated_translate (f : 𝓢(Fin k → Space,ℂ)) (hf : HasCompactSupport f)
    (hs : ∀ x ∈ tsupport f, Function.Injective x) (v : Space) :
    HasCompactSupport (orbitTranslate (fun _ => v) f) ∧
    ∀ x ∈ tsupport (orbitTranslate (fun _ => v) f), Function.Injective x := by
  let D := fun _ : Fin k => v
  have hc := hf.image (show Continuous (fun x => x - D) by fun_prop)
  have ht : tsupport (orbitTranslate D f) ⊆ (fun x => x-D) '' tsupport f := by
    refine closure_minimal (fun x hx => ?_) hc.isClosed
    change orbitTranslate D f x ≠ 0 at hx
    rw [orbitTranslate_apply] at hx
    exact ⟨x+D,subset_tsupport _ hx,add_sub_cancel_right _ _⟩
  refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) ht,fun x hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := ht hx
  intro i j hij
  change y i - v = y j - v at hij
  exact hs y hy (by simpa using hij)

private def direction (k : ℕ) (i : Fin 4) : Fin k → Space :=
  fun _ => EuclideanSpace.single i 1

private theorem direction_le (i : Fin 4) : ‖direction k i‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  simp [direction]

private def coordinate (j : Fin k) (i : Fin 4) : (Fin k → Space) →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.proj j)

private theorem coordinate_le (j : Fin k) (i : Fin 4) (x : Fin k → Space) :
    |coordinate j i x| ≤ ‖x‖ :=
  (PiLp.norm_apply_le (x j) i).trans (norm_le_pi_norm x j)

private theorem constant_sum (v : Space) :
    ∑ i : Fin 4, v i • direction k i = (fun _ => v : Fin k → Space) := by
  funext j
  rw [Finset.sum_apply]
  simpa only [direction,Pi.smul_apply,EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

/-- A tempered functional invariant on compact separated tests in
each coordinate admits a correction agreeing on those tests and
invariant on the entire Schwartz space. The derivative order is kept. -/
theorem invariant_extension {w m : ℕ} {C : ℝ} (T : 𝓢(Fin k → Space,ℂ) →L[ℂ] ℂ)
    (hC : 0 ≤ C) (hb : ∀ f, ‖T f‖ ≤ C * jetSize w m f)
    (hT : ∀ f : 𝓢(Fin k → Space,ℂ), HasCompactSupport f →
      (∀ x ∈ tsupport f, Function.Injective x) → ∀ (i : Fin 4) (t : ℝ),
        T (orbitTranslate (t • (fun _ => EuclideanSpace.single i 1)) f) = T f) :
    ∃ (U : 𝓢(Fin k → Space,ℂ) →L[ℂ] ℂ) (D : ℝ), 0 ≤ D ∧
      (∀ f, ‖U f‖ ≤ D * jetSize (w+8) m f) ∧
      (∀ f : 𝓢(Fin k → Space,ℂ), HasCompactSupport f →
        (∀ x ∈ tsupport f, Function.Injective x) → U f = T f) ∧
      ∀ (v : Space) f, U (orbitTranslate (fun _ => v) f) = U f := by
  rcases isEmpty_or_nonempty (Fin k) with h | hj
  · letI := h
    refine ⟨T,C,hC,?_,fun _ _ _ => rfl,?_⟩
    · intro f
      refine (hb f).trans (mul_le_mul_of_nonneg_left ?_ hC)
      apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
      intro i hi
      exact Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℂ _ ℂ)
        (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hi).trans
          (Prod.mk_le_mk.mpr ⟨Nat.le_add_right _ _,le_rfl⟩)))
    · intro v f
      have he : orbitTranslate (fun _ => v) f = f := by
        ext x
        rw [orbitTranslate_apply,Subsingleton.elim (x + (fun _ => v)) x]
      rw [he]
  obtain ⟨j⟩ := hj
  have main (s : Finset (Fin 4)) :
      ∃ (U : 𝓢(Fin k → Space,ℂ) →L[ℂ] ℂ) (D : ℝ), 0 ≤ D ∧
        (∀ f, ‖U f‖ ≤ D * jetSize (w+2*s.card) m f) ∧
        (∀ f : 𝓢(Fin k → Space,ℂ), HasCompactSupport f →
          (∀ x ∈ tsupport f, Function.Injective x) → U f = T f) ∧
        ∀ i ∈ s, ∀ (t : ℝ) f, U (orbitTranslate (t • direction k i) f) = U f := by
    induction s using Finset.induction_on with
    | empty => exact ⟨T,C,hC,by simpa using hb,fun _ _ _ => rfl,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨U,D,hD,hU,hagree,hinv⟩ := ih
      have hshift (g : 𝓢(Fin k → Space,ℂ)) (hg : HasCompactSupport g)
          (hs : tsupport g ⊆ {x | Function.Injective x}) (t : ℝ) :
          U (orbitTranslate (t • direction k i) g) = U g := by
        have hsep := fun x hx => hs (a:=x) hx
        obtain ⟨hc',hs'⟩ := separated_translate g hg hsep (t • EuclideanSpace.single i 1)
        exact (hagree _ hc' hs').trans ((hT g hg hsep i t).trans (hagree g hg hsep).symm)
      have he : coordinate j i (direction k i) = 1 := by
        change (EuclideanSpace.single i (1:ℝ)) i = 1
        simp
      obtain ⟨V,A,hA,hV,hmatch,hnew,hprev⟩ := axis_extension (coordinate j i) (direction k i)
        (coordinate_le j i) (direction_le i) he U hD hU _ hshift
      refine ⟨V,A,hA,?_,fun f hf hs => (hmatch f hf (fun _ hx => hs _ hx)).trans
        (hagree f hf hs),?_⟩
      · rw [Finset.card_insert_of_notMem hi,Nat.mul_succ,← Nat.add_assoc]
        exact hV
      · intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact hnew
        · have hil : i ≠ l := by rintro rfl; exact hi hl
          intro t
          apply hprev _ _ (hinv l hl t)
          rw [map_smul]
          change t • (EuclideanSpace.single l (1:ℝ)) i = (0:ℝ)
          simp [hil]
  obtain ⟨U,D,hD,hU,hagree,hinv⟩ := main Finset.univ
  refine ⟨U,D,hD,by simpa using hU,hagree,fun v f => ?_⟩
  rw [← constant_sum v]
  suffices ∀ s : Finset (Fin 4), U (orbitTranslate (∑ i ∈ s, v i • direction k i) f) = U f from
    this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact congrArg U (SchwartzMap.ext fun x => by rw [orbitTranslate_apply,add_zero])
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,← orbitTranslate_comp,hinv _ (Finset.mem_univ _) _ _,ih]

end
end Paper.Occupied
