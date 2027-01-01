import TargetReconstruction.Periodic.EnergyForm

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace Energy

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
variable {n m : ℕ}

/-- A matrix element with a single test between two translated families. -/
def el (G : Points V) (o : Ops V) (ε : ℝ) (v : V) (g : Test) (c : Fin n → ℂ) (d : Fin m → ℂ)
    (F : Fin n → Pos V) (K : Fin m → Pos V) : ℂ :=
  ∑ i, ∑ j, conj (c i) * d j * value G (rf o (back ε (F i).1) ++ (v,g) :: back ε (K j).1)

theorem el_ordered {ε : ℝ} (hε : 0 < ε) {g : Test} (hc : HasCompactSupport g)
    (hs : ∀ x ∈ tsupport g, |x 3| ≤ ε / 2) (v : V) (F K : Pos V) :
    Decreasing (rf o (back ε F.1) ++ (v,g) :: back ε K.1) := by
  have h1 := back_past hε.le F.2
  have h2 := back_past hε.le K.2
  refine ordered_append (rf_ordered h1.1) ⟨fun p hp => ?_, List.pairwise_cons.2
    ⟨fun q hq x hx y hy => ?_, h2.1.2⟩⟩ fun p hp q hq x hx y hy => ?_
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact hc
    · exact h2.1.1 p hp
  · obtain ⟨r, hr, w, hw, e⟩ := back_supp hq hy
    linarith [(abs_le.1 (hs x hx)).1, K.2.2 r hr w hw]
  · obtain ⟨p', hp', x', hx', e1⟩ := rf_supp hp hx
    obtain ⟨r, hr, w, hw, e⟩ := back_supp hp' hx'
    have h3 := F.2.2 r hr w hw
    rcases List.mem_cons.1 hq with rfl | hq
    · linarith [(abs_le.1 (hs y hy)).2]
    · linarith [h2.2 q hq y hy]

theorem el_sum (h : ValueLaws o G) {ε : ℝ} (hε : 0 < ε) {f : Test} (hc : HasCompactSupport f)
    (hs : ∀ x ∈ tsupport f, |x 3| ≤ ε / 2) (v : V) {ι : Type} (g : ι → Test)
    (hg : ∀ i, tsupport (g i) ⊆ tsupport f) (J : Finset ι) (e : f = ∑ l ∈ J, g l)
    (c : Fin n → ℂ) (d : Fin m → ℂ) (F : Fin n → Pos V) (K : Fin m → Pos V) :
    el G o ε v f c d F K = ∑ l ∈ J, el G o ε v (g l) c d F K := by
  classical
  let S := fun p : Test => tsupport p ⊆ tsupport f
  have ord : ∀ {p : Test}, S p → ∀ F K : Pos V, Decreasing (rf o (back ε F.1) ++ (v,p) :: back ε K.1) :=
    fun {p} hp F K => el_ordered hε (hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hp)
      (fun x hx => hs x (hp hx)) v F K
  have key : ∀ I : Finset ι, S (∑ l ∈ I, g l) ∧ ∀ F K : Pos V,
      value G (rf o (back ε F.1) ++ (v, ∑ l ∈ I, g l) :: back ε K.1) =
        ∑ l ∈ I, value G (rf o (back ε F.1) ++ (v, g l) :: back ε K.1) := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      have z : S 0 := by simp [S, tsupport, FunLike.coe_zero]
      rw [Finset.sum_empty]
      refine ⟨z, fun F K => ?_⟩
      rw [Finset.sum_empty]
      have a := h.linear_test _ _ 1 v _ _ (ord z F K) (ord z F K)
      rw [one_smul, zero_add, one_mul] at a
      exact (add_left_cancel (a.symm.trans (add_zero _).symm))
    | insert i I hi ih =>
      rw [Finset.sum_insert hi]
      have z : S (g i + ∑ l ∈ I, g l) :=
        (tsupport_add (⇑(g i)) (⇑(∑ l ∈ I, g l))).trans (Set.union_subset (hg i) ih.1)
      refine ⟨z, fun F K => ?_⟩
      rw [Finset.sum_insert hi, ← ih.2]
      simpa only [one_smul, one_mul] using h.linear_test _ _ 1 v _ _ (ord (hg i) F K) (ord ih.1 F K)
  unfold el
  refine Eq.symm (Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_)))
  have := (key J).2 (F i) (K j)
  rw [← e] at this
  rw [this, Finset.mul_sum]

end Energy
end
end TargetReconstruction.Periodic
