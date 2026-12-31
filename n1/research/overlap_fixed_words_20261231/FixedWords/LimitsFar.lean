import FixedWords.Selection
import FixedWords.Far
import Recon.Proof.LimitWords

/-! Local and distant bounds of the selected correlations, following Recon.Proof.LimitWords. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open scoped Topology
open Filter Function Metric GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.Split LatticeDag.BoundsSplit LatticeDag.FieldNodes SchwartzKernel
open Recon.Smooth

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

theorem bounded_limits (hA : Basis R z D) : LimitBdd R := fun s k V y hy => by
  obtain ⟨r, hr, ho⟩ := exists_apart hy
  have dis : ∀ i j, i < j → Disjoint (closedBall (y i) r) (closedBall (y j) r) := fun i j l =>
    Set.disjoint_left.2 fun x hx hx' => lt_irrefl _ (ho i j l x hx x hx')
  obtain ⟨A, t, hA0, h⟩ := (windows_A hA V (fun j => isCompact_closedBall (y j) r) dis).sub s.hp s.hc
  obtain ⟨m, hm⟩ := sup_le_sn (V := E4) t
  refine ⟨r, hr, m, A, fun f hf => ?_⟩
  obtain ⟨b, h1, h2⟩ := iterLim_S s V (hf.ordered ho)
  have le : semi t f ≤ ∏ j, sn m (f j) := Finset.prod_le_prod (fun j _ => apply_nonneg _ _) fun j _ => hm _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le hA0)
  refine le_of_tendsto h2.norm ?_
  filter_upwards [h1, h] with i hb hi
  refine le_of_forall_pos_le_add fun η hη => ?_
  exact le_of_tendsto hb.norm (hi.1 f hf η hη)

theorem far_limits (hA : Basis R z D) (hS : SeamTranslation D) (hT : LatticeTranslation R) (mul : LimitMulti R) : FarBdd R := by
  intro s u v h
  have hm := mul s
  classical
  set a := u.length
  set b := v.length
  let f₁ : Fin a → Test := fun j => (u.get j).2
  let f₂ : Fin b → Test := fun j => (v.get j).2
  let F : ℝ → Fin (a + b) → Test := fun t => Fin.append f₁ fun j => shiftT (t • e0) (f₂ j)
  let U : (Fin (a + b) → Label) → Wd := fun V => List.ofFn fun j => (V (Fin.castAdd b j), f₁ j)
  let W : (Fin (a + b) → Label) → Wd := fun V => List.ofFn fun j => (V (Fin.natAdd a j), f₂ j)
  have e : ∀ V t, U V ++ mv (t • e0) (W V) = List.ofFn fun j => (V j, F t j) := fun V t => by
    simp only [U, W, mv, List.map_ofFn, F]
    rw [List.ofFn_add]
    congr 2
    · funext j; simp [Fin.append_left]
    · funext j; simp [Fin.append_right]
  let V₀ : Fin (a + b) → Label := Fin.append (fun j => (u.get j).1) fun j => (v.get j).1
  have eU : U V₀ = u := by
    conv_rhs => rw [ofFn_word u]
    simp only [U, V₀, Fin.append_left, f₁]; rfl
  have eW : W V₀ = v := by
    conv_rhs => rw [ofFn_word v]
    simp only [W, V₀, Fin.append_right, f₂]; rfl
  have mv0 : ∀ l : Wd, mv ((0 : ℝ) • e0) l = l := fun l => by
    unfold mv; refine (List.map_congr_left fun p _ => ?_).trans (List.map_id l)
    show (p.1, _) = p
    ext x
    · rfl
    · show p.2 (x - (0 : ℝ) • e0) = p.2 x; rw [zero_smul, sub_zero]
  have o0 : TimeOrdered (F 0) := by
    have h0 : Ordered (List.ofFn fun j => (V₀ j, F 0 j)) := by rw [← e, mv0, eU, eW]; exact h
    refine ⟨fun j => h0.1 (V₀ j, F 0 j) ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩), fun i j hij => ?_⟩
    exact (List.pairwise_ofFn.1 h0.2) hij
  have oV : ∀ V, Ordered (U V ++ W V) := fun V => by
    have := tuple_ordered (V := V) o0
    rwa [← e, mv0] at this
  have oF : ∀ t : ℝ, 0 ≤ t → TimeOrdered (F t) := fun t ht => by
    have h0 := far_ordered (oV V₀) ht
    rw [e] at h0
    refine ⟨fun j => h0.1 (V₀ j, F t j) ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩), fun i j hij => ?_⟩
    exact (List.pairwise_ofFn.1 h0.2) hij
  have key : ∀ (σ : Finset (Fin (a + b))) (V : Fin (a + b) → Label), (∀ j, j ∉ σ → V j ∈ D.G) → ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖s.S (a + b) V (F t)‖ ≤ C := by
    intro σ
    induction σ using Finset.induction_on with
    | empty =>
      intro V hV
      obtain ⟨C, hC⟩ := far_generators hA hS hT s (oV V) (by
        have := e V 0
        rw [mv0] at this
        rw [this]
        intro p hp
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp
        exact hV j (by simp))
      exact ⟨C, fun t ht => by have := hC t ht; rwa [e, val_ofFn] at this⟩
    | insert i σ hi ih =>
      intro V hV
      have : ∀ X ∈ Submodule.span ℂ D.G, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖s.S (a + b) (update V i X) (F t)‖ ≤ C := by
        intro X hX
        induction hX using Submodule.span_induction with
        | mem x hx =>
          refine ih _ fun j hj => ?_
          by_cases h : j = i
          · subst h; simpa using hx
          · rw [update_of_ne h]; exact hV j (by simp [h, hj])
        | zero => exact ⟨0, fun t ht => by
            have := (hm (a + b)).smulL V (F t) i 0 0 (oF t ht)
            rw [zero_smul, zero_mul] at this; rw [this, norm_zero]⟩
        | add x y _ _ hx hy =>
          obtain ⟨C, hC⟩ := hx
          obtain ⟨C', hC'⟩ := hy
          refine ⟨C + C', fun t ht => ?_⟩
          rw [(hm (a + b)).addL V (F t) i x y (oF t ht)]
          exact (norm_add_le _ _).trans (add_le_add (hC t ht) (hC' t ht))
        | smul c x _ hx =>
          obtain ⟨C, hC⟩ := hx
          refine ⟨‖c‖ * C, fun t ht => ?_⟩
          rw [(hm (a + b)).smulL V (F t) i c x (oF t ht), norm_mul]
          exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _)
      have := this (V i) (by rw [hA.conventions.span]; trivial)
      rwa [update_eq_self] at this
  obtain ⟨C, hC⟩ := key Finset.univ V₀ (by simp)
  refine ⟨C, fun t ht => ?_⟩
  have := hC t ht
  rwa [← val_ofFn s.S, ← e, eU, eW] at this

end FixedWords

#print axioms FixedWords.bounded_limits
#print axioms FixedWords.far_limits
