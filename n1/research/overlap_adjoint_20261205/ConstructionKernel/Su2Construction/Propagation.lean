import Su2Construction.Range

/-! Finite products add hopping radii, with a simultaneous bound on the
set of link variables entering each full row. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1PolarityConvergenceU01 ActualU1PolaritySpectralU01

variable {n d e : ℕ} [NeZero n] {x y z : Site n} {U V : Config n}
    {A B : Config n → Op n}

theorem here (x : Site n) (d : ℕ) : reachable d x x := ⟨[],Nat.zero_le _,rfl⟩

theorem reachable.mono (h : reachable d x y) (hde : d ≤ e) : reachable e x y := by
  obtain ⟨p,hp,eq⟩ := h
  exact ⟨p,hp.trans hde,eq⟩

theorem reachable.follow (h : reachable d x y) (k : reachable e y z) :
    reachable (d+e) x z := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := k
  exact ⟨p++q,by simpa only [List.length_append] using Nat.add_le_add hp hq,
    List.foldl_append⟩

theorem agreeAt.restrict (h : agreeAt e x U V) (hde : d ≤ e) : agreeAt d x U V :=
  fun y hy => h y (hy.mono hde)

theorem agreeAt.follow (h : agreeAt (d+e) x U V) (hy : reachable d x y) :
    agreeAt e y U V := fun z hz => h z (hy.follow hz)

theorem LocalRows.mono (h : LocalRows d A) (hde : d ≤ e) : LocalRows e A where
  range U i j hxy := h.range U i j (fun k => hxy (k.mono hde))
  equal U V i j hxy := h.equal U V i j (hxy.restrict hde)

theorem LocalRows.add (ha : LocalRows d A) (hb : LocalRows d B) :
    LocalRows d (fun U => A U + B U) where
  range U i j h := by simp only [Matrix.add_apply,ha.range U i j h,hb.range U i j h,add_zero]
  equal U V i j h := by simp only [Matrix.add_apply,ha.equal U V i j h,hb.equal U V i j h]

theorem LocalRows.sub (ha : LocalRows d A) (hb : LocalRows d B) :
    LocalRows d (fun U => A U - B U) where
  range U i j h := by simp only [Matrix.sub_apply,ha.range U i j h,hb.range U i j h,sub_zero]
  equal U V i j h := by simp only [Matrix.sub_apply,ha.equal U V i j h,hb.equal U V i j h]

theorem LocalRows.scale (ha : LocalRows d A) (c : ℂ) :
    LocalRows d (fun U => c • A U) where
  range U i j h := by simp only [Matrix.smul_apply,ha.range U i j h,smul_zero]
  equal U V i j h := by simp only [Matrix.smul_apply,ha.equal U V i j h]

theorem LocalRows.mul (ha : LocalRows d A) (hb : LocalRows e B) :
    LocalRows (d+e) (fun U => A U * B U) where
  range U i j h := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h₁ : reachable d i.1 k.1
    · rw [hb.range U k j (fun h₂ => h (h₁.follow h₂)), mul_zero]
    · rw [ha.range U i k h₁,zero_mul]
  equal U V i j h := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [ha.equal U V i k (h.restrict (Nat.le_add_right d e))]
    by_cases h₁ : reachable d i.1 k.1
    · rw [hb.equal U V k j (h.follow h₁)]
    · rw [ha.range V i k h₁,zero_mul,zero_mul]

theorem sum_rows {ι : Type} (s : Finset ι) (M : ι → Config n → Op n)
    (hm : ∀ i ∈ s, LocalRows d (M i)) : LocalRows d (fun U => ∑ i ∈ s, M i U) where
  range U i j h := by
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun l hl => (hm l hl).range U i j h
  equal U V i j h := by
    rw [Matrix.sum_apply,Matrix.sum_apply]
    exact Finset.sum_congr rfl fun l hl => (hm l hl).equal U V i j h

theorem constant_spin (M : Matrix (Fin 4) (Fin 4) ℂ) :
    LocalRows 0 (fun _ : Config n => liftSpin M) where
  range _ i j h := by
    have hn : i.1 ≠ j.1 := fun e => h (e ▸ here i.1 0)
    simp [liftSpin,hn]
  equal _ _ _ _ _ := rfl

theorem identity_rows (d : ℕ) : LocalRows d (fun _ : Config n => (1:Op n)) where
  range _ i j h := by
    have hn : i ≠ j := by rintro rfl; exact h (here i.1 d)
    simp [Matrix.one_apply,hn]
  equal _ _ _ _ _ := rfl

theorem LocalRows.power (ha : LocalRows d A) (j : ℕ) :
    LocalRows (d*j) (fun U => (A U)^j) := by
  induction j with
  | zero => simp only [mul_zero,pow_zero]; exact identity_rows _
  | succ j ih =>
    simp only [Nat.mul_succ,pow_succ]
    exact ih.mul ha

end XuGap.Su2Construction
end
