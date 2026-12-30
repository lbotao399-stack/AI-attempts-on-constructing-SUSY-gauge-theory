import Recon.Stmt.Fibres
import Recon.Proof.Slab
import GoT.Lib.Lorentz
import XuGap.OriginalU05OSCompletion851

/-! # The node `StateGroup`

The clauses `symm` and `pos` of `State` make `pair ν` a positive form on the combinations of words; the merged
`originalU05OSCompletion851` completes it. The maps `shift` and `turnC` keep the form, so they extend to unitary maps;
their laws hold on words, hence on the completion. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace Recon.StGroup

/-! ### Extension by density -/

section extend
variable {V H : Type} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Continuous maps that agree on a dense range agree. -/
theorem eq_of_dense {r : V →ₗ[ℂ] H} (d : DenseRange r) {f g : H → H} (hf : Continuous f) (hg : Continuous g)
    (e : ∀ v, f (r v) = g (r v)) (x : H) : f x = g x :=
  congrFun (d.equalizer hf hg (funext e)) x

/-- An invertible map that keeps the norm on a dense range extends to a unitary map. -/
theorem exists_unitary {r : V →ₗ[ℂ] H} (d : DenseRange r) (S S' : V →ₗ[ℂ] V) (h : ∀ v, S (S' v) = v) (h' : ∀ v, S' (S v) = v)
    (n : ∀ v, ‖r (S v)‖ = ‖r v‖) : ∃ u : H ≃ₗᵢ[ℂ] H, ∀ v, r (S v) = u (r v) := by
  have d' : Dense (LinearMap.range r : Set H) := by rw [LinearMap.range_coe]; exact d
  obtain ⟨g, eg, -⟩ := exists_extend r d' (r ∘ₗ S) zero_le_one fun v => by rw [one_mul]; exact (n v).le
  obtain ⟨g', eg', -⟩ := exists_extend r d' (r ∘ₗ S') zero_le_one fun v => by
    rw [one_mul, LinearMap.comp_apply, ← n, h]
  simp only [LinearMap.comp_apply] at eg eg'
  refine ⟨⟨LinearEquiv.ofLinear g.toLinearMap g'.toLinearMap ?_ ?_, fun x => ?_⟩, fun v => (eg v).symm⟩
  · ext x
    exact eq_of_dense d (g.continuous.comp g'.continuous) continuous_id (fun v => by simp [eg, eg', h]) x
  · ext x
    exact eq_of_dense d (g'.continuous.comp g.continuous) continuous_id (fun v => by simp [eg, eg', h']) x
  · change ‖g x‖ = ‖x‖
    exact congrFun (d.equalizer g.continuous.norm continuous_norm (funext fun v => by
      change ‖g (r v)‖ = ‖r v‖
      rw [eg, n])) x

end extend

/-! ### Laws on words -/

section laws
variable {T : Theory}

theorem map_map {f g k : List (T.L × Test) → List (T.L × Test)} (e : ∀ l, f (g l) = k l) (X : Combo T) :
    Finsupp.lmapDomain ℂ ℂ f (Finsupp.lmapDomain ℂ ℂ g X) = Finsupp.lmapDomain ℂ ℂ k X := by
  rw [← funext (f := f ∘ g) e]
  exact Finsupp.mapDomain_comp.symm

theorem map_id {f : List (T.L × Test) → List (T.L × Test)} (e : ∀ l, f l = l) (X : Combo T) : Finsupp.lmapDomain ℂ ℂ f X = X := by
  rw [funext (g := id) e]
  exact Finsupp.mapDomain_id

theorem shift_shift (x y : E4) (X : Combo T) : shift T x (shift T y X) = shift T (x + y) X :=
  map_map (fun l => by
    rw [List.map_map]
    refine List.map_congr_left fun p _ => Prod.ext rfl (SchwartzMap.ext fun z => ?_)
    simp [sub_sub]) X

theorem shift_zero (X : Combo T) : shift T 0 X = X :=
  map_id (fun l => by
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun p _ => Prod.ext rfl (SchwartzMap.ext fun z => by simp)) X

theorem pb_apply (A : SL2) (h : Test) (x : E4) : GoT.pb A h x = h (lorentz A⁻¹ x) := rfl

theorem turn_turn (A B : SL2) (X : Combo T) : turnC A (turnC B X) = turnC (A * B) X :=
  map_map (fun l => by
    rw [Sectors.turn, Sectors.turn, List.map_map]
    refine List.map_congr_left fun p _ => Prod.ext ?_ (SchwartzMap.ext fun z => ?_)
    · change T.rot _ (T.rot _ p.1) = T.rot _ p.1
      rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, ← map_mul]
    · change GoT.pb A (GoT.pb B p.2) z = GoT.pb (A * B) p.2 z
      rw [pb_apply, pb_apply, pb_apply, mul_inv_rev, Lorentz.lorentz_mul]) X

theorem turn_one (X : Combo T) : turnC 1 X = X :=
  map_id (fun l => by
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun p _ => Prod.ext ?_ (SchwartzMap.ext fun z => ?_)
    · change T.rot (1, Matrix.SpecialLinearGroup.map (starRingEnd ℂ) 1) p.1 = p.1
      rw [map_one, ← Prod.one_eq_mk, map_one, Module.End.one_apply]
    · change GoT.pb 1 p.2 z = p.2 z
      rw [pb_apply, inv_one, Lorentz.lorentz_one]) X

theorem turn_shift (A : SL2) (x : E4) (X : Combo T) : turnC A (shift T x X) = shift T (lorentz A x) (turnC A X) :=
  (map_map (k := fun l => l.map fun p => (T.rot (A, Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A) p.1, GoT.pb A (Deriv.tr x p.2)))
    (fun l => by rw [Sectors.turn, List.map_map]; rfl) X).trans (map_map (fun l => by
      rw [Sectors.turn, List.map_map]
      refine List.map_congr_left fun p _ => Prod.ext rfl (SchwartzMap.ext fun z => ?_)
      change Deriv.tr (lorentz A x) (GoT.pb A p.2) z = GoT.pb A (Deriv.tr x p.2) z
      simp only [SchwartzMap.compSubConstCLM_apply, pb_apply, map_sub, GoT.lorentz_inv]) X).symm

/-- The positive form of a state. -/
def core {N c s} {ν : Values T} (h : State N c s ν) : PreInnerProductSpace.Core ℂ (Combo T) where
  inner := pair ν
  conj_inner_symm x y := (h.symm y x).symm
  re_inner_nonneg := h.pos
  add_left x y z := by
    simp only [pair, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun l _ => ?_
    exact Finsupp.sum_add_index' (fun _ => by simp) fun _ a b => by simp only [map_add, add_mul]
  smul_left x y a := by
    change pair ν (a • x) y = conj a * pair ν x y
    rw [pair, pair, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun l _ => ?_
    rw [Finsupp.sum_smul_index' fun _ => by simp, Finsupp.mul_sum]
    exact Finsupp.sum_congr fun _ _ => by simp only [smul_eq_mul, map_mul, mul_assoc]

end laws
end Recon.StGroup

namespace Recon
open StGroup

/-- The completion of the combinations of words, with the two unitary groups. -/
theorem stateGroup : StateGroup := by
  intro T N c s ν h
  obtain ⟨H, ng, ip, cs, r, d, inn, -⟩ := XuGap.NativeSchwartz.originalU05OSCompletion851 (core h)
  replace inn : ∀ Y X, ⟪r Y, r X⟫_ℂ = pair ν Y X := inn
  have nr {S : Combo T →ₗ[ℂ] Combo T} (hS : ∀ X, pair ν (S X) (S X) = pair ν X X) (X) : ‖r (S X)‖ = ‖r X‖ := by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, inn, inn, hS]
  choose tra ht using fun x : E4 => exists_unitary d (shift T x) (shift T (-x))
    (fun X => by rw [shift_shift, add_neg_cancel, shift_zero]) (fun X => by rw [shift_shift, neg_add_cancel, shift_zero])
    (nr fun X => h.trans x X X)
  choose lor hl using fun A : SL2 => exists_unitary d (turnC (T := T) A) (turnC A⁻¹)
    (fun X => by rw [turn_turn, mul_inv_cancel, turn_one]) (fun X => by rw [turn_turn, inv_mul_cancel, turn_one])
    (nr fun X => h.lor A X X)
  refine ⟨H, ng, ip, cs, r, tra,
    { toFun := lor
      map_one' := LinearIsometryEquiv.ext (eq_of_dense d (lor 1).continuous continuous_id fun X => by rw [← hl, turn_one]; rfl)
      map_mul' := fun A B => LinearIsometryEquiv.ext (eq_of_dense d (lor (A * B)).continuous ((lor A).continuous.comp (lor B).continuous)
        fun X => by
          change lor (A * B) (r X) = lor A (lor B (r X))
          rw [← hl, ← hl, ← hl, turn_turn]) },
    ⟨d, fun X Y => inn Y X⟩, ht, hl, fun x y => ?_, fun A x => ?_⟩
  · exact eq_of_dense d (tra (x + y)).continuous ((tra x).continuous.comp (tra y).continuous) fun X => by
      rw [← ht, ← ht, ← ht, shift_shift]
  · exact eq_of_dense d ((lor A).continuous.comp (tra x).continuous) ((tra (lorentz A x)).continuous.comp (lor A).continuous) fun X => by
      change lor A (tra x (r X)) = tra (lorentz A x) (lor A (r X))
      rw [← ht, ← hl, ← hl, ← ht, turn_shift]

example : StateGroup := stateGroup

end Recon
