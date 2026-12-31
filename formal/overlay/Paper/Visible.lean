import Paper.FibreTube
import Paper.SupportLimit

/-! # A field-strength plaquette at a matter site

The rotation leaves every two-link transport fixed. It is applied
to exactly the same Haar variable before or after restoring the
transports. At other sites the selected faces remain unchanged. -/

namespace Paper.Readings
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {N : ℕ+}

open Occupied

/-- Translate the fine field so the chosen direction-zero link starts
at a neighbour of a matter site. -/
def shifted (U : GaugeField (N*2)) : GaugeField (N*2) :=
  fun e => U (e.1 - unitStep 2,e.2)

theorem shifted_continuous : Continuous (shifted (N:=N)) :=
  continuous_pi fun _ => continuous_apply _

theorem shifted_face (U : GaugeField (N*2)) (y : Lattice (N*2)) (i j : Fin 4) :
    plaquette (shifted U) y i j = plaquette U (y-unitStep 2) i j := by
  have a (k : Fin 4) : y+unitStep k-unitStep 2 = y-unitStep 2+unitStep k := by abel
  simp only [plaquette,shifted,a]

theorem shifted_weight (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) :
    wilsonWeight β c (shifted U) = wilsonWeight β c U := by
  simp only [wilsonWeight,Fintype.prod_prod_type (α₁:=Lattice (N*2)),shifted_face]
  exact Fintype.prod_equiv (Equiv.subRight (unitStep 2 : Lattice (N*2))) _ _ (fun _ => rfl)

theorem shifted_curvature (U : GaugeField (N*2)) :
    curvatureSum (shifted U) = curvatureSum U := by
  rw [curvatureSum,curvatureSum,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp_rw [shifted_face]
  exact Fintype.sum_equiv (Equiv.subRight (unitStep 2 : Lattice (N*2))) _ _ (fun _ => rfl)

/-- This rotation preserves the two-link products and changes the
(0,1) field-strength plaquette at just one matter site. -/
def rotate (x : Lattice N) (s : ℝ) :=
  turnLink (N:=N*2) (fineSite x+unitStep 1,0) 0 s

theorem shifted_rotate (x : Lattice N) (s : ℝ) (U : GaugeField (N*2)) :
    shifted (rotate x s U) = Occupied.move x s (shifted U) := by
  funext ⟨y,i⟩
  have a : (y-unitStep 2,i) = (fineSite x+unitStep 1,0) ↔ (y,i) = (unusedSite x,0) := by
    rw [Prod.mk.injEq,Prod.mk.injEq,sub_eq_iff_eq_add]
    rfl
  by_cases h : (y,i) = (unusedSite x,0)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp [shifted,rotate,Occupied.move,turnLink,unusedSite]
  unfold shifted rotate Occupied.move turnLink
  rw [Function.update_of_ne (mt a.mp h),Function.update_of_ne h]

theorem rotate_root (x : Lattice N) (s : ℝ) (U : GaugeField (N*2)) (y : Lattice N) (j : Fin 4) :
    rotate x s U (fineSite y,j) = U (fineSite y,j) :=
  Function.update_of_ne (fun h => site_odd y x 1 (congrArg Prod.fst h.symm)) ..

theorem rotate_shift (x : Lattice N) (s : ℝ) (U : GaugeField (N*2)) (y : Lattice N) (i : Fin 4) :
    rotate x s U (fineSite y+unitStep i,i) = U (fineSite y+unitStep i,i) := by
  have z : (fineSite y + unitStep i,i) ≠ (fineSite x + unitStep 1,(0 : Fin 4)) := by
    intro h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    have c := (neighbor_eq a).2
    exact (by decide : (1:Fin 4) ≠ 0) (c.symm.trans b)
  exact Function.update_of_ne z ..

theorem rotate_products (x : Lattice N) (s : ℝ) (U : GaugeField (N*2)) :
    fermionLinks (rotate x s U) = fermionLinks U := by
  funext ⟨y,i⟩
  unfold fermionLinks
  rw [rotate_root,rotate_shift]

theorem rotate_insert (x : Lattice N) (s : ℝ) (V : GaugeField N) (Y : GaugeField (N*2)) :
    Retained.insert V (rotate x s Y) = rotate x s (Retained.insert V Y) := by
  funext ⟨z,i⟩
  by_cases h : ∃ y : Lattice N, fineSite y = z
  · obtain ⟨y,rfl⟩ := h
    rw [rotate_root,Retained.first,Retained.first,rotate_shift]
  rw [Retained.remaining _ _ _ _ h]
  have e : ¬∃ y : Lattice N, fineSite y = fineSite x+unitStep 1 := by
    rintro ⟨y,h'⟩
    exact site_odd y x 1 h'.symm
  unfold rotate turnLink
  by_cases a : (z,i) = (fineSite x+unitStep 1,(0:Fin 4))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
    rw [Function.update_self,Function.update_self,Retained.remaining _ _ _ _ e]
  rw [Function.update_of_ne a,Function.update_of_ne a,Retained.remaining _ _ _ _ h]

theorem rotate_preserves (x : Lattice N) (s : ℝ) :
    MeasurePreserving (rotate x s) (gaugeMeasure (N*2)) (gaugeMeasure (N*2)) :=
  turnLink_preserves ..

theorem rotate_embedding (x : Lattice N) (s : ℝ) : MeasurableEmbedding (rotate x s) := by
  have i (t : ℝ) (U : GaugeField (N*2)) : rotate x (-t) (rotate x t U) = U := by
    rw [rotate,rotate,← turnLink_add,neg_add_cancel,turnLink_zero]
  exact (MeasurableEquiv.mk ⟨rotate x s,rotate x (-s),i s,fun U => by
    have := i (-s) U; rwa [neg_neg] at this⟩ (rotate_preserves x _).measurable
    (rotate_preserves x _).measurable).measurableEmbedding

/-- The root face in the (0,1) plane belongs to the physical readings. -/
def visible (d : ℝ) (x : Lattice N) : Set (GaugeField (N*2)) :=
  {U | size (plaquette U (fineSite x) 0 1) ≤ d}

/-- Include all six faces incident to the chosen transverse link. -/
def patch (d : ℝ) (x : Lattice N) : Set (GaugeField (N*2)) :=
  shifted ⁻¹' smallAt d x

theorem visible_closed (d : ℝ) (x : Lattice N) : IsClosed (visible d x) :=
  isClosed_le (((continuous_subtype_val.comp (plaquette_continuous ..)).sub
    continuous_const).norm) continuous_const

theorem patch_closed (d : ℝ) (x : Lattice N) : IsClosed (patch d x) :=
  (smallAt_closed d x).preimage shifted_continuous

theorem visible_face (U : GaugeField (N*2)) (x : Lattice N) :
    plaquette (shifted U) (unusedSite x - unitStep 1) 0 1 = plaquette U (fineSite x) 0 1 := by
  rw [shifted_face,unusedSite,show fineSite x + unitStep 1 + unitStep 2 -
    unitStep 1 - unitStep 2 = fineSite x by abel]

theorem patch_visible (d : ℝ) (x : Lattice N) : patch d x ⊆ visible d x := by
  intro U h
  have b := (show shifted U ∈ smallAt d x from h) 1 (by decide)
  change size (plaquette U (fineSite x) 0 1) ≤ d
  rw [← visible_face]
  exact b.2

theorem other_visible {x y : Lattice N} (h : x ≠ y)
    (s d : ℝ) (U : GaugeField (N*2)) : rotate x s U ∈ visible d y ↔ U ∈ visible d y := by
  have z : (fineSite y + unitStep 1,(0:Fin 4)) ≠ (fineSite x + unitStep 1,0) := by
    intro e
    exact h (site_injective (add_right_cancel (congrArg Prod.fst e))).symm
  change size (plaquette _ _ _ _) ≤ _ ↔ size (plaquette _ _ _ _) ≤ _
  unfold plaquette
  rw [rotate_root,rotate_root]
  unfold rotate turnLink
  rw [Function.update_of_ne z,Function.update_of_ne (show (fineSite y + unitStep 0,(1:Fin 4)) ≠
      (fineSite x + unitStep 1,0) from fun e => (by decide : (1:Fin 4) ≠ 0) (congrArg Prod.snd e))]

theorem other_patch {x y : Lattice N} (h : x ≠ y)
    (s d : ℝ) (U : GaugeField (N*2)) : rotate x s U ∈ patch d y ↔ U ∈ patch d y := by
  change shifted (rotate x s U) ∈ smallAt d y ↔ _
  rw [shifted_rotate,smallAt_unchanged h]
  rfl

theorem leaves_visible {d s : ℝ} (u : 0 < d) (v : size (arc 0 s) = 3*d)
    (x : Lattice N) {U : GaugeField (N*2)} (m : U ∈ visible d x) :
    rotate x s U ∉ visible d x := by
  intro a
  change size (plaquette U (fineSite x) 0 1) ≤ d at m
  change size (plaquette (rotate x s U) (fineSite x) 0 1) ≤ d at a
  rw [← visible_face] at m a
  rw [shifted_rotate,move_backward x s (shifted U) (by decide : (1:Fin 4) ≠ 0)] at a
  let g := plaquette (shifted U) (unusedSite x - unitStep 1) 0 1
  let z := shifted U (unusedSite x - unitStep 1,1)
  have q := size_mul g⁻¹ (g*(z*(arc 0 s)⁻¹*z⁻¹))
  rw [inv_mul_cancel_left,size_conj,size_inv,v,size_inv] at q
  change size g ≤ d at m
  change size (g*(z*(arc 0 s)⁻¹*z⁻¹)) ≤ d at a
  linarith only [q,m,a,u]

theorem rotate_weight {c : SU2 → ℝ} (hc : IsCutoff c)
    {β d s : ℝ} (b : 0 ≤ β) (u : 0 < d)
    (f : ∀ g h : SU2, size g ≤ 4*d → size h ≤ 4*d → c g / 2 ≤ c h)
    (v : size (arc 0 s) = 3*d) (x : Lattice N)
    {U : GaugeField (N*2)} (a : U ∈ patch d x) :
    Real.exp (-(48*β*d^2))/64 * wilsonWeight β c U ≤ wilsonWeight β c (rotate x s U) := by
  have k := move_weight hc b u f v x (U:=shifted U) a
  rw [← shifted_rotate,shifted_weight,shifted_weight,
    div_pow,← Real.exp_nat_mul] at k
  rw [show Real.exp (-(48*β*d^2))/64 = Real.exp ((6:ℕ) * (-(8*β*d^2))) / (2:ℝ)^6 by
    norm_num
    ring_nf]
  exact k

end
end Paper.Readings
