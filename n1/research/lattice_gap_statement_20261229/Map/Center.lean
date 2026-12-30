import LatticeGap.Nodes
import WardProof.SectorModel
import XuGap.ActualTestShift

/-! Part of node C2. A theory with several vacua gives the three hypotheses of upstream's theorem that the commutant of
all fields is commutative. The words of upstream's `SYM` bridge are used with the clauses `Fields` only. -/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory Set
open GoT GoT.Ward GoT.WardProof.SectorModel LatticeGap
namespace LatticeMap
variable {T : Theory} {b : Base T} {Φ : XuGap.ContinuumFields b.J.resolution (Bool × Lab T)}

theorem ground (h : Fields T) (P : FieldPins b Φ) : b.J.cut 0 Φ.vacuum = Φ.vacuum := by
  rw [P.vacuum, jcut]
  refine (b.K.low 0 _).mp fun f hf => ?_
  have z : PoincareRep.symbol f 0 = 0 := by
    by_contra n
    exact Set.disjoint_left.mp hf (subset_tsupport _ n) (by simp)
  have e : ∫ x, f x = PoincareRep.symbol f 0 := by simp [PoincareRep.symbol]
  simp only [h.vacuum_trans]
  rw [integral_smul_const, e, z, zero_smul]

theorem cyclic (h : Fields T) (P : FieldPins b Φ) : Φ.cyclic := by
  intro v p
  choose w hw e using fun n : ℕ => h.cyclic (low b v) p (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => ⟨up b (w n), local_gen P _ (hw n)⟩, ?_⟩
  refine squeeze_zero (fun n => apply_nonneg _ _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [map_sub_rev]
  exact (pieces_le b p _).trans (e n).le

theorem move (P : FieldPins b Φ) (i) (f : XuGap.SpaceTest) (hf : HasCompactSupport (⇑f : XuGap.Momentum → ℂ))
    (y : XuGap.Momentum) (v : b.J.resolution.smooth) :
    b.J.translate y ((Φ.smear i f).act v) = (Φ.smear i (XuGap.actualTestShift y f)).act (b.J.translate y v) := by
  have hs : HasCompactSupport (⇑(XuGap.actualTestShift y f) : XuGap.Momentum → ℂ) :=
    hf.comp_homeomorph (Homeomorph.subRight y)
  have iso (a c : T.H) : ⟪b.J.U (XuGap.splitPosition y) a, b.J.U (XuGap.splitPosition y) c⟫_ℂ = ⟪a, c⟫_ℂ := by
    rw [b.trans, b.trans]; exact (T.U.trans y).inner_map_map _ _
  refine Subtype.ext ?_
  refine ext_inner_left ℂ fun u => ?_
  have cl : IsClosed {u : T.H | ⟪u, (b.J.translate y ((Φ.smear i f).act v) : T.H)⟫_ℂ =
      ⟪u, ((Φ.smear i (XuGap.actualTestShift y f)).act (b.J.translate y v) : T.H)⟫_ℂ} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (fun w hw => ?_) cl (b.J.resolution.dense u)
  let w₀ : b.J.resolution.smooth := b.J.translate (-y) ⟨w, hw⟩
  have hw₀ : b.J.translate y w₀ = ⟨w, hw⟩ := by
    refine Subtype.ext ?_
    change b.J.U (XuGap.splitPosition y) (b.J.U (XuGap.splitPosition (-y)) w) = w
    rw [b.trans, b.trans, ← T.U.trans_add, add_neg_cancel]
    have z : T.U.trans 0 (T.U.trans 0 w) = T.U.trans 0 w := by rw [← T.U.trans_add, add_zero]
    exact (T.U.trans 0).injective z
  change ⟪((⟨w, hw⟩ : b.J.resolution.smooth) : T.H), _⟫_ℂ = ⟪((⟨w, hw⟩ : b.J.resolution.smooth) : T.H), _⟫_ℂ
  rw [Φ.sample i _ hs, ← hw₀]
  refine (iso _ _).trans ?_
  rw [Φ.sample i f hf]
  refine Eq.trans ?_ (integral_add_right_eq_self (μ := (volume : Measure XuGap.Momentum)) (fun x => XuGap.actualTestShift y f x *
    (Φ.form i).read x (b.J.translate y w₀) (b.J.translate y v)) y)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [XuGap.actualTestShift_apply, add_sub_cancel_right, P.translate]

/-- The three hypotheses of `XuGap.actualCommonGraph_exactAbelian` and `XuGap.actualCommonCenterPVM_exists`. -/
theorem center_inputs (h : Fields T) (P : FieldPins b Φ) :
    Dense (↑(Φ.generated.map b.J.resolution.smooth.subtype) : Set T.H) ∧ b.J.cut 0 Φ.vacuum = Φ.vacuum ∧
      ∀ i (f : XuGap.SpaceTest), HasCompactSupport (⇑f : XuGap.Momentum → ℂ) → ∀ y, ∀ v : b.J.resolution.smooth,
        b.J.translate y ((Φ.smear i f).act v) = (Φ.smear i (XuGap.actualTestShift y f)).act (b.J.translate y v) :=
  ⟨Φ.cyclic_hilbert (cyclic h P), ground h P, move P⟩

end LatticeMap
