import LatticeCentre.Half
import LatticeCentre.Ordered

/-! Restore the full limiting scalar reflection law, for each fixed
period, label, distance and test, without any mirror rule on coefficients. -/

noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set GoT LatticeGap LatticeDag LatticeDag.BoundsSplit

namespace LatticeCentre

variable {tr : Trajectory} {D : Notes tr}

theorem reflected.sum {i : ℕ} {V : Label} {μ : Fin 4} {I : Type} (s : Finset I) (u : I → Test)
    (c : Conventions D) (h : ∀ a ∈ s, reflected D i V μ (u a)) :
    reflected D i V μ (∑ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have e : reflT μ 0 = 0 := by
      apply SchwartzMap.ext
      intro x
      exact star_zero ℂ
    unfold reflected
    simp only [e, (c.linear _ _ _).map_zero, star_zero, sub_zero]
    exact tendsto_const_nhds
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have L := (h a (Finset.mem_insert_self a s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [add_zero] at L
    apply L.congr
    intro N
    have e (f g : Test) : reflT μ (f + g) = reflT μ f + reflT μ g := by
      apply SchwartzMap.ext
      intro x
      exact star_add _ _
    rw [e, (c.linear _ _ _).map_add, (c.linear _ _ _).map_add, star_add]
    abel

theorem reflection (g : Grid D) (c : Conventions D) (t : ScalarTranslation D)
    (p : ReflectionPositive D) (v : ∀ i N, vac (massless tr) i N ≠ 0)
    (law : OneMap.Covariant D.R) (θ : ∀ μ V, D.θ μ V = Symmetry.lrefl (μ - 1) V) :
    ScalarReflection D := by
  obtain ⟨_, _, split⟩ := Board.exists_split 0
  filter_upwards [small_patches g c t p v law θ, tr.side_lim.eventually_ge_atTop 0] with i a hi V hv μ δ f d hin
  have compact : HasCompactSupport f := by
    refine (isCompact_closedBall (0 : E4) (2 * (tr.side i))).of_isClosed_subset (isClosed_tsupport _) ?_
    intro x hx
    refine cube hi fun ν => ?_
    have h := hin _ List.mem_cons_self x hx ν
    rw [PiLp.zero_apply, sub_zero]
    linarith
  obtain ⟨s, x, u, _, eq, sub, _, _⟩ := split f compact 1 one_pos le_rfl
  change reflected D i V μ f
  rw [eq]
  apply reflected.sum s u c
  intro j _
  refine a V hv μ δ _ d ?_ (x j) ?_
  · intro w hw y hy ν
    obtain rfl := List.mem_singleton.mp hw
    exact hin _ List.mem_cons_self _ ((sub j).1 hy) ν
  · exact fun y hy => by simpa using cube zero_le_one ((sub j).2 y hy)

end LatticeCentre

#print axioms LatticeCentre.reflected.sum
#print axioms LatticeCentre.reflection
