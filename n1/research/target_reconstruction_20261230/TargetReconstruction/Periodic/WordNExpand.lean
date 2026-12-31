import TargetReconstruction.Periodic.WordNWrap

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace WordN


theorem size_nonneg (r : ℕ) (f : Test) : 0 ≤ size r f := apply_nonneg _ _

theorem size_pos (r : ℕ) {f : Test} (hf : f ≠ 0) : 0 < size r f := by
  by_contra! h
  apply hf
  ext x
  have h0 : SchwartzMap.seminorm ℂ 0 0 f ≤ size r f :=
    (Finset.le_sup (f := SchwartzMap.seminorm ℂ 0)
      (show 0 ∈ Finset.range (r + 1) by simp)) f
  have h1 := SchwartzMap.le_seminorm ℂ 0 0 f x
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
  exact norm_le_zero_iff.mp (h1.trans (h0.trans h))

def normal (r : ℕ) (f : Test) : Test := ((size r f : ℂ)⁻¹) • f

theorem size_normal (r : ℕ) {f : Test} (hf : f ≠ 0) : size r (normal r f) ≤ 1 := by
  have hp := size_pos r hf
  unfold normal
  unfold size at hp ⊢
  rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le]
  exact le_of_eq (inv_mul_cancel₀ hp.ne')

theorem normal_supp (r : ℕ) (f : Test) : tsupport (normal r f) ⊆ tsupport f := by
  apply closure_mono
  intro x hx h
  exact hx (by simp [normal,h])

theorem normal_nonempty (r : ℕ) {f : Test} (hf : f ≠ 0) : (tsupport (normal r f)).Nonempty := by
  by_contra hn
  have h : normal r f = 0 := by
    ext x
    by_contra hne
    exact hn ⟨x, subset_tsupport _ hne⟩
  have hp := size_pos r hf
  simp [normal, hp.ne', hf] at h

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {o : Ops V} {d : ℕ → ℝ} {S : ℕ → Word V → ℂ} {i : ℕ}


def singleLabel (b : Bool) (v : V) : Label V := (v,b,unitQ,unitQ,false)

theorem single_read (o : Ops V) (b : Bool) (v : V) : rho o (singleLabel b v) = part o b v := by
  change o.rot (1,bar 1) _ = _
  rw [map_one]
  exact rot_one o _

variable {δ : ℝ}

theorem test_zero (h : PeriodicLaws o d S) {u w : Word V} {v : V}
    (hs : Separate (d i) (u ++ (v,(0:Test)) :: w)) :
    S i (u ++ (v,0) :: w) = 0 := by
  have he := h.linear_test i u w 1 v 0 0 hs hs
  simpa using he

theorem scale (h : PeriodicLaws o d S) {u w : Word V} {v : V} {f : Test}
    (hd : 0 < δ) (hw : Nice (d i) δ (u ++ (v,f) :: w)) (r : ℕ) (hf : f ≠ 0) :
    ‖S i (u ++ (v,f) :: w)‖ = size r f * ‖S i (u ++ (v,normal r f) :: w)‖ := by
  have hz : Nice (d i) δ (u ++ (v,(0:Test)) :: w) :=
    nice_slot hw (by simp [tsupport, FunLike.coe_zero])
  have h1 := h.linear_test i u w (size r f) v (normal r f) 0
    (sep hd (nice_slot hw (normal_supp r f))) (sep hd hz)
  have hp := size_pos r hf
  rw [test_zero h (sep hd hz), add_zero, add_zero, normal, smul_inv_smul₀ (by exact_mod_cast hp.ne')] at h1
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
  rfl

/-- A choice of one parity component and a normalized test in each slot. -/
def Fits (r : V × Test → ℕ) (e : V × Test) (a : Label V × Test) : Prop :=
  a.1.1 = e.1 ∧ tsupport a.2 ⊆ tsupport e.2 ∧ (tsupport a.2).Nonempty ∧ size (r e) a.2 ≤ 1

theorem expand (h : PeriodicLaws o d S) (hd : 0 < δ)
    (r : V × Test → ℕ) (B : V × Test → ℝ)
    (w u : Word V) (hw : Nice (d i) δ (u ++ w))
    (C : ℝ) (hp : 0 ≤ C) (hb : ∀ e ∈ w, 0 ≤ B e)
    (bound : ∀ a, List.Forall₂ (Fits r) w a →
      ‖S i (u ++ a.map (readField o))‖ ≤ C * (w.map B).prod) :
    ‖S i (u ++ w)‖ ≤ C * (w.map fun e => 2 * B e * size (r e) e.2).prod := by
  induction w generalizing u C with
  | nil => exact bound [] .nil
  | cons e w ih =>
    rcases e with ⟨v,f⟩
    rw [List.map_cons,List.prod_cons]
    have b0 := hb (v,f) (by simp)
    have bt := fun e he => hb e (List.mem_cons_of_mem _ he)
    by_cases hf : f = 0
    · subst f
      rw [test_zero h (sep hd hw), norm_zero]
      have pt : 0 ≤ (w.map fun e => 2 * B e * size (r e) e.2).prod := by
        apply List.prod_nonneg
        simp only [List.forall_mem_map]
        intro e he
        exact mul_nonneg (by have := bt e he; positivity) (size_nonneg _ _)
      exact mul_nonneg hp (mul_nonneg (mul_nonneg (by positivity) (size_nonneg _ _)) pt)
    let k := r (v,f)
    let g := normal k f
    let p := (w.map fun e => 2 * B e * size (r e) e.2).prod
    have each (b : Bool) : ‖S i (u ++ (part o b v,f) :: w)‖ ≤ size k f * (C * B (v,f) * p) := by
      have ht : Nice (d i) δ (u ++ (part o b v,f) :: w) := nice_slot hw (Set.Subset.refl _)
      rw [scale h hd ht k hf]
      apply mul_le_mul_of_nonneg_left _ (size_nonneg _ _)
      have hn : Nice (d i) δ (u ++ (part o b v,g) :: w) := nice_slot ht (normal_supp k f)
      have hs : Fits r (v,f) (singleLabel b v,g) :=
        ⟨rfl,normal_supp k f,normal_nonempty k hf,size_normal k hf⟩
      have hh := ih (u ++ [(part o b v,g)]) (by simpa using hn) (C * B (v,f)) (mul_nonneg hp b0) bt
        (fun a ha => by
          simpa [readField,single_read,mul_assoc] using bound _ (.cons hs ha))
      simpa [p] using hh
    let L := slot h (sep hd hw)
    have he : L v = L (part o false v) + L (part o true v) := by rw [← map_add, parts]
    change ‖L v‖ ≤ C * (2 * B (v,f) * size k f * p)
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (each false) (each true)).trans ?_)
    exact le_of_eq (by ring)

end WordN
end
end TargetReconstruction.Periodic
