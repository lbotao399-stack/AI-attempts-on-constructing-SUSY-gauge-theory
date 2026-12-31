import GapAverage.Port.SectorExpansion
import LatticeDag.SectorNodes
import GapAverage.Port.SectorRoot.Dense

/-! # Bounded operators that commute with the translations and the fields

They form a closed algebra (`good`, `good_closed`). The relation with a field is stated weakly, on smooth vectors, so that it passes to norm limits. On smooth
vectors it holds as an equation (`field_comm`), and the operators commute with the energy (`energy_comm`). -/

noncomputable section

open scoped ContDiff ComplexConjugate InnerProductSpace

open GoT GoT.Theory GoT.PoincareRep LatticeGap

namespace SectorRoot

section rep

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U : PoincareRep H}

theorem smooth_of_comm {A : H →L[ℂ] H} (h : ∀ x v, A (U.trans x v) = U.trans x (A v)) {v : H} (hv : v ∈ U.smooth) : A v ∈ U.smooth := by
  change ContDiff ℝ ∞ fun x => U.trans x (A v)
  simp only [← h]
  exact (A.restrictScalars ℝ).contDiff.comp (show ContDiff ℝ ∞ fun x => U.trans x v from hv)

/-- The restriction to smooth vectors. -/
def restrict (A : H →L[ℂ] H) (h : ∀ x v, A (U.trans x v) = U.trans x (A v)) : Module.End ℂ U.smooth where
  toFun v := ⟨A v, smooth_of_comm h v.2⟩
  map_add' v w := Subtype.ext (map_add A (v : H) w)
  map_smul' c v := Subtype.ext (map_smul A c (v : H))

theorem gen_comm (A : H →L[ℂ] H) (h : ∀ x v, A (U.trans x v) = U.trans x (A v)) (e : E4) :
    Commute (restrict A h) (U.gen e) := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  change A (fderiv ℝ (fun x => U.trans x v) 0 e) = fderiv ℝ (fun x => U.trans x (A v)) 0 e
  simp only [← h]
  have d := (ContDiff.differentiable (show ContDiff ℝ ∞ fun x => U.trans x v from v.2) (by simp)).differentiableAt (x := (0 : E4)) |>.hasFDerivAt
  have := HasFDerivAt.comp (g := A.restrictScalars ℝ) (f := fun x => U.trans x (v : H)) (0 : E4) (A.restrictScalars ℝ).hasFDerivAt d
  exact (congrArg (fun L : E4 →L[ℝ] H => L e) this.fderiv).symm

theorem energy_comm (A : H →L[ℂ] H) (h : ∀ x v, A (U.trans x v) = U.trans x (A v)) (k : ℕ) :
    Commute (restrict A h) (U.energy k) :=
  (((Commute.one_right _).add_right ((gen_comm A h _).smul_right _))).pow_right k

end rep

variable {T : Theory}

/-- The weak relation with all fields. -/
def Weak (A : T.H →L[ℂ] T.H) : Prop :=
  ∀ V (h : Test), HasCompactSupport h → ∀ v w : T.U.smooth,
    ⟪(w : T.H), A (T.field V h v : T.H)⟫_ℂ = ⟪(T.field (T.star V) (Deriv.cj h) w : T.H), A (v : T.H)⟫_ℂ

theorem field_comm (hT : Fields T) {A : T.H →L[ℂ] T.H} (c : ∀ x v, A (T.U.trans x v) = T.U.trans x (A v)) (h : Weak A) {V : T.L} {f : Test}
    (hf : HasCompactSupport f) (v : T.U.smooth) : restrict A c (T.field V f v) = T.field V f (restrict A c v) :=
  Move.ext_weak T.U fun w => (h V f hf v w).trans (hT.field_star V f (Deriv.cj f) (fun _ => rfl) (restrict A c v) w).symm

/-- The algebra of these operators. -/
def good (hT : Fields T) : Subalgebra ℝ (T.H →L[ℂ] T.H) where
  carrier := {A | (∀ x v, A (T.U.trans x v) = T.U.trans x (A v)) ∧ Weak A}
  mul_mem' {A B} hA hB := by
    refine ⟨fun x v => ?_, fun V h hh v w => ?_⟩
    · rw [ContinuousLinearMap.mul_apply, hB.1, hA.1]; rfl
    · have e : B (T.field V h v : T.H) = (T.field V h (restrict B hB.1 v) : T.H) := congrArg Subtype.val (field_comm hT hB.1 hB.2 hh v)
      rw [ContinuousLinearMap.mul_apply, e, hA.2 V h hh]; rfl
  add_mem' {A B} hA hB := by
    refine ⟨fun x v => ?_, fun V h hh v w => ?_⟩
    · rw [_root_.add_apply, hA.1, hB.1, ← map_add]; rfl
    · rw [_root_.add_apply, inner_add_right, hA.2 V h hh, hB.2 V h hh, ← inner_add_right]; rfl
  algebraMap_mem' r := by
    have e (v : T.H) : (algebraMap ℝ (T.H →L[ℂ] T.H) r) v = (r : ℂ) • v := by
      rw [Algebra.algebraMap_eq_smul_one]; rfl
    refine ⟨fun x v => ?_, fun V h hh v w => ?_⟩
    · rw [e, e, map_smul]
    · rw [e, e, inner_smul_right, inner_smul_right, hT.field_star V h (Deriv.cj h) (fun _ => rfl) v w]

theorem good_closed (hT : Fields T) : IsClosed (good hT : Set (T.H →L[ℂ] T.H)) := by
  have c (v : T.H) : Continuous fun A : T.H →L[ℂ] T.H => A v := (ContinuousLinearMap.apply ℂ T.H v).continuous
  have e : (good hT : Set (T.H →L[ℂ] T.H)) = {A | (∀ x v, A (T.U.trans x v) = T.U.trans x (A v)) ∧ Weak A} := rfl
  rw [e, Set.setOf_and]
  refine IsClosed.inter ?_ ?_
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun v => isClosed_eq (c _) ((T.U.trans x).continuous.comp (c v))
  · simp only [Weak, Set.setOf_forall]
    exact isClosed_iInter fun V => isClosed_iInter fun h => isClosed_iInter fun _ => isClosed_iInter fun v => isClosed_iInter fun w =>
      isClosed_eq (continuous_const.inner (c _)) (continuous_const.inner (c _))

end SectorRoot
