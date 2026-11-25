-- SPDX-License-Identifier: Apache-2.0
import MarkedCourseResponse
import YM.MergeProof.West.Lais

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace YM.OctoberReview
open MeasureTheory Lattice Wilson RG Marker Source Extra.Histories MergeProof MergeProof.Accent
open Next.Rank Edition Baler Value Glyph Thirst Alarm Push GridApprox.Nil Motion Spindle Atlas Cells
open scoped BigOperators

/-- Changing the stiffness in the forward block changes the whole signed or complex
    input density by at most the untagged conditional variation in integrated norm. -/
theorem changed_push_distance {c f : Side} (S : StepData c f) {G : Gauge}
    (b : S.patch.Branches S.kernel G) (β γ : ℝ)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Config G f → X) (hF : Integrable F (prior G f)) :
    (∫ V, ‖S.push γ F V-S.push β F V‖ ∂prior G c) ≤
      courseFactor S G β γ * ∫ U, ‖F U‖ ∂prior G f := by
  let T := fun (U : Config G f) (V : Config G c) =>
    S.density γ U V • F U-S.density β U V • F U
  have hβ := S.isKernel b β
  have hγ := S.isKernel b γ
  have hi : Integrable (fun x : Config G f × Config G c => ‖T x.1 x.2‖)
      ((prior G f).prod (prior G c)) :=
    ((StepData.push_integrand hγ F hF).sub (StepData.push_integrand hβ F hF)).norm
  have hw (U : Config G f) (V : Config G c) :
      ‖T U V‖ = |S.density γ U V-S.density β U V| * ‖F U‖ := by
    dsimp [T]
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ ∫ V, ∫ U, ‖T U V‖ ∂prior G f ∂prior G c := by
      apply integral_mono
        ((StepData.push_integrable hγ F hF).sub (StepData.push_integrable hβ F hF)).norm
        hi.integral_prod_right
      intro V
      change ‖S.push γ F V-S.push β F V‖ ≤ ∫ U, ‖T U V‖ ∂prior G f
      unfold StepData.push
      rw [← integral_sub (StepData.push_slice hγ V F hF) (StepData.push_slice hβ V F hF)]
      exact norm_integral_le_integral_norm _
    _ = ∫ U, ∫ V, ‖T U V‖ ∂prior G c ∂prior G f :=
      (integral_integral_swap hi).symm
    _ ≤ ∫ U, courseFactor S G β γ * ‖F U‖ ∂prior G f := by
      apply integral_mono hi.integral_prod_left (hF.norm.const_mul _)
      intro U
      simp_rw [hw]
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (untagged_course_variation S b β γ U) (norm_nonneg _)
    _ = _ := integral_const_mul ..

variable {G : Gauge} (C : Family G) (N k p m : ℕ) {d : Fin (m+1) → ℕ}
    (v : (i : Fin (m+1)) → C.label (d i)) (b : ℝ) (Y : Points (m+1)) (hk : k < N)

/-- Physical mixed-degree source, its inherited fine density and its actual coarse push.
    No scalarization or projection of the replica source polynomial is made. -/
theorem issued_mixed_source_changed_push (τ : Course C N p k) (γ : ℝ) :
    let S := C.path.levels.clock.op k p
    let F := IssuedX C b Y hk.le p v
    let X := τ.flow F (k+1) hk
    (∫ V, ‖S.push γ X V-τ.flow F k hk.le V‖ ∂prior G (C.side k p)) ≤
      courseFactor S G (C.path.β N p (k+1)) γ *
        ∫ U, ‖X U‖ ∂prior G (C.side (k+1) p) := by
  dsimp only
  let F := IssuedX C b Y hk.le p v
  have hf : Integrable F (prior G (C.side N p)) :=
    (Array.stamped_cont _ _ (origin_intX C b Y (k:=k) (N:=N) p v)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [τ.flow_step _ k hk, τ.same (k+1) k.le_succ hk]
  exact changed_push_distance _ (C.path.levels.blocks k p).branches _ _ _ (τ.flow_int F hf (k+1) hk)

variable {W : Bid.Worth} {u ψ φ δ : ℕ → ℝ} {r : ℕ → ℕ} {ζ : ℕ → ℕ → ℝ}
    {D : ∀ N p m : ℕ, m < N → GaugeDoor (C.path.rep N p (m+1)) (C.path.rep N p m)}

open scoped Classical

/-- The actual mixed-degree physical supplier gives all finite witnesses once.
    Its full field reconstruction compares with the changed forward push. -/
theorem actual_mixed_source_supplier (H : C.Makes) (hp : ∀ i, C.ref (d i) ≤ k)
    (τ : Course C N p k) (h : Geyser C W u ψ φ δ ζ r D)
    (he : Drake (Stock.census (Listens C b (v:=m+1) hk.le p))
      (C.path.rep N p k).p.B (seats C b Y hk.le p))
    (hK : Extra.Multi.Occupancy (seats C b Y hk.le p) (r k))
    {x : ℝ} (hv : 0 < x) (hX : ∀ i, x * paid C (d i) k N p (v i) ≤ ζ (d i) k) (γ : ℝ) :
    let Q := C.path.rep N p k
    let S := C.path.levels.clock.op k p
    let f := seats C b Y hk.le p
    let X := τ.flow (IssuedX C b Y hk.le p v) (k+1) hk
    ∃ (Z : Neat (C.side k p) → Burst G (C.side k p) Q.p.threshold),
      IsoVac _ Z (C.path.levels.clock.forcedAllowance k) ∧
      ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
        (A : ι → SourceAt G f) (K : κ → Lifted G f Q.p.threshold),
        Unpacks A Q.p (fun _ => x) Q.p.supportExponent 1 ∧
        Unfold (p:=Q.p) K (fun _ => x) Q.p.supportExponent 1 ∧
        (∀ i, 2 ≤ (A i).fires.val.card) ∧ (∀ i, 2 ≤ (K i).fires.val.card) ∧
        fabricatedX Y hk.le b v Z A K H hp = BillsX C b Y hk.le p v τ ∧
        (∫ V, ‖S.push γ X V - fabricatedX Y hk.le b v Z A K H hp V‖ ∂prior G (C.side k p)) ≤
          courseFactor S G (C.path.β N p (k+1)) γ * ∫ U, ‖X U‖ ∂prior G (C.side (k+1) p) := by
  obtain ⟨Z,hZ,ι,κ,hι,hκ,A,K,hA,hK',hA₂,hK₂,hEq⟩ :=
    caughtX C N k p m v b Y hk H hp τ h he hK hv hX
  refine ⟨Z,hZ,ι,κ,hι,hκ,A,K,hA,hK',hA₂,hK₂,hEq,?_⟩
  rw [hEq]
  exact issued_mixed_source_changed_push C N k p m v b Y hk τ γ

end YM.OctoberReview
