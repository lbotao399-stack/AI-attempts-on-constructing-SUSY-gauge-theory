import DenseTests
import WindowLimit

/-! # A countable comparison family independent of both regulators

Both the volume and the spacings may differ. The local bounds have to
hold only eventually and may depend on the order, labels and window.
-/
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 16000
set_option maxRecDepth 6000
namespace Paper.Occupied
open MeasureTheory Filter TopologicalSpace
open scoped Topology SchwartzMap
noncomputable section
variable {j : ℕ}

def chiralFunctional (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    (u : Fin j → Bool) (r : ℕ) :=
  windowFunctional r (orderedWindow r) (fun _ h => h.1)
    (fun x : Fin j → Lattice N => fun i => position a (x i)) (chiralSample N a β c Z u)

def onBall (r : ℕ) (f : 𝓢(Fin j → Space,ℂ)) :=
  (⟨f,f.continuous⟩ : C(Fin j → Space,ℂ)).restrict
    (Metric.closedBall (0:Fin j → Space) ((r:ℝ)+1))

theorem chiralFunctional_eval (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ)
    (Z : Matrix Field Field ℂ) (u : Fin j → Bool) (r : ℕ) (f : 𝓢(Fin j → Space,ℂ))
    (hf : ∀ y, f y ≠ 0 → orderedWindow r y) :
    chiralFunctional N a β c Z u r (onBall r f) =
      latticeCorrelation (N:=N) a β c Z (fun i => .bilinear (u i)) f := by
  rw [chiralFunctional,onBall,windowFunctional_eval _ _ _ _ _ f f.continuous hf]
  unfold latticeCorrelation
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [chiralSample,← mul_assoc,mul_comm (f _)]
  rfl

theorem chiralFunctional_bound (N : ℕ → ℕ+) (a β : ℕ → ℝ) (c : ℕ → SU2 → ℝ)
    (Z : ℕ → Matrix Field Field ℂ) (u : Fin j → Bool) (r : ℕ)
    (hb : ∃ M : ℝ, ∀ᶠ n in atTop, ∑ x ∈ chiralWindow (N n) (a n) j r,
        ‖chiralSample (N n) (a n) (β n) (c n) (Z n) u x‖ ≤ M) :
    ∃ M : ℝ, ∀ᶠ n in atTop, ‖chiralFunctional (N n) (a n) (β n) (c n) (Z n) u r‖ ≤ M := by
  obtain ⟨M,hM⟩ := hb
  refine ⟨M,?_⟩
  filter_upwards [hM] with n hn
  exact le_trans (windowFunctional_norm _ _ _ _ _ _ (chiralWindow_mem _ _)) hn

theorem chiral_dense_comparison (j : ℕ) :
    ∃ S : Set 𝓢(Fin j → Space,ℂ), S.Countable ∧ (∀ f ∈ S, TimeOrdered f) ∧
      ∀ (N N' : ℕ → ℕ+) (a a' β β' : ℕ → ℝ) (c c' : ℕ → SU2 → ℝ)
        (Z W : ℕ → Matrix Field Field ℂ) (u : Fin j → Bool),
      (∀ r, ∃ M : ℝ, ∀ᶠ n in atTop, ∑ x ∈ chiralWindow (N n) (a n) j r,
        ‖chiralSample (N n) (a n) (β n) (c n) (Z n) u x‖ ≤ M) →
      (∀ r, ∃ M : ℝ, ∀ᶠ n in atTop, ∑ x ∈ chiralWindow (N' n) (a' n) j r,
        ‖chiralSample (N' n) (a' n) (β' n) (c' n) (W n) u x‖ ≤ M) →
      (∀ f ∈ S, Tendsto (fun n =>
        latticeCorrelation (N:=N n) (a n) (β n) (c n) (Z n) (fun i => .bilinear (u i)) f -
        latticeCorrelation (N:=N' n) (a' n) (β' n) (c' n) (W n) (fun i => .bilinear (u i)) f)
        atTop (𝓝 0)) →
      ∀ f : 𝓢(Fin j → Space,ℂ), TimeOrdered f → Tendsto (fun n =>
        latticeCorrelation (N:=N n) (a n) (β n) (c n) (Z n) (fun i => .bilinear (u i)) f -
        latticeCorrelation (N:=N' n) (a' n) (β' n) (c' n) (W n) (fun i => .bilinear (u i)) f)
        atTop (𝓝 0) := by
  classical
  let X (r : ℕ) := {f : 𝓢(Fin j → Space,ℂ) // TimeOrdered f ∧
    ∀ y, f y ≠ 0 → orderedWindow r y}
  choose T hc ht using fun r => dense_measurements (fun f : X r => onBall r f.val)
  refine ⟨⋃ r, Subtype.val '' T r,Set.countable_iUnion fun r => (hc r).image _,?_,?_⟩
  · intro f hf
    obtain ⟨r,hr⟩ := Set.mem_iUnion.mp hf
    obtain ⟨g,_,rfl⟩ := hr
    exact g.property.1
  intro N N' a a' β β' c c' Z W u hl hr hd f hf
  obtain ⟨r,hf'⟩ := orderedWindow_support f hf
  obtain ⟨A,ha⟩ := chiralFunctional_bound N a β c Z u r (hl r)
  obtain ⟨B,hb⟩ := chiralFunctional_bound N' a' β' c' W u r (hr r)
  let L := fun n => chiralFunctional (N n) (a n) (β n) (c n) (Z n) u r -
    chiralFunctional (N' n) (a' n) (β' n) (c' n) (W n) u r
  have he (n : ℕ) (g : X r) : L n (onBall r g.val) =
      latticeCorrelation (N:=N n) (a n) (β n) (c n) (Z n) (fun i => .bilinear (u i)) g.val -
      latticeCorrelation (N:=N' n) (a' n) (β' n) (c' n) (W n) (fun i => .bilinear (u i)) g.val := by
    unfold L
    rw [sub_apply,
      chiralFunctional_eval _ _ _ _ _ _ _ _ g.property.2,
      chiralFunctional_eval _ _ _ _ _ _ _ _ g.property.2]
  refine (ht r L (A+B) ?_ ?_ ⟨f,hf,hf'⟩).congr (fun n => he n ⟨f,hf,hf'⟩)
  · filter_upwards [ha,hb] with n hn hn'
    exact (norm_sub_le _ _).trans (add_le_add hn hn')
  intro g hg
  exact (hd _ (Set.mem_iUnion.mpr ⟨r,g,hg,rfl⟩)).congr (fun n => (he n g).symm)

end
end Paper.Occupied
