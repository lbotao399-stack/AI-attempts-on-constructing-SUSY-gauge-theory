import SelectedSector.SignedSurface
import SelectedSector.CrossTable

/-! Only values at the equator enter transfer. A concrete realization
pulls the outputs through the field equivalence and reads both
inputs through the common finite slot window. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {W V : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    {α : Type} {ρ : SphereLaw} {G : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : AngleModes ρ G E} {O : WilsonTable E W} {P : WilsonTable E V}
    {e : V ≃ₗ[ℂ] W}

structure ReadsTable (e : V ≃ₗ[ℂ] W) (O : WilsonTable E W) (P : WilsonTable E V) : Prop where
  local_c : O.integrable → P.integrable
  value : ∀ z v w t, e (P.value v w z t) = O.value (e v) (e w) z t

variable (a : ReadsTable e O P)

include a in
theorem ReadsTable.gradient (ω : UnitSphere₃) (s v : V) (t : ℝ) :
    e (P.gradientAt A ω s v t) = O.gradientAt A ω (e s) (e v) t := by
  simp only [WilsonTable.gradientAt,map_smul,map_sub,a.value]

include a in
theorem ReadsTable.ray (ω : UnitSphere₃) (s v : V) (t : ℝ) :
    e (P.rayValue A ω s v t) = O.rayValue A ω (e s) (e v) t := by
  simp only [WilsonTable.rayValue,map_add,a.value]

include a in
theorem ReadsTable.curl (ω : UnitSphere₃) (s u v w : V) (t : ℝ) :
    e (P.curlAt A ω s u v w t) = O.curlAt A ω (e s) (e u) (e v) (e w) t := by
  simp only [WilsonTable.curlAt,map_add,map_smul,a.gradient,a.ray]

variable {m : ℕ} (e : V ≃ₗ[ℂ] W) (T : SlotTable E W m)

def pullSlots : SlotTable E V m where
  n := T.n
  c := T.c
  op j :=
    { toFun := fun z => (LinearMap.llcomp ℂ (SlotSpace m) W V e.symm.toLinearMap).comp (T.op j z)
      map_add' := by intro x y; ext; simp
      map_smul' := by intro c x; ext; simp }

theorem pullSlots.read (p : W →ₗ[ℂ] SlotSpace m) (q : V →ₗ[ℂ] SlotSpace m)
    (he : ∀ v, q v = p (e v)) :
    ReadsTable e (T.extend p) ((pullSlots e T).extend q) where
  local_c h := h
  value z v w t := by
    unfold WilsonTable.value
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul,SlotTable.extend_apply,SlotTable.extend_apply,he,he]
    exact congrArg ((T.c j t) • ·) (e.apply_symm_apply _)

#print axioms XuGap.SelectedSector.ReadsTable
#print axioms XuGap.SelectedSector.ReadsTable.gradient
#print axioms XuGap.SelectedSector.ReadsTable.ray
#print axioms XuGap.SelectedSector.ReadsTable.curl
#print axioms XuGap.SelectedSector.pullSlots
#print axioms XuGap.SelectedSector.pullSlots.read
end XuGap.SelectedSector
