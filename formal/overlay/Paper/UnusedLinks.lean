import Paper.HardSet
import Paper.Marked

/-! # Fine links absent from every target field

Translate the link at 2x+1+e₁+e₂ in direction 0. Neither the
two-link hops nor the field strength based at a matter site changes.
The six incident plaquettes are disjoint for distinct x. -/

namespace Paper.Occupied
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {N : ℕ+}

/-- These fine sites have two even coordinates. Neither endpoint used
by the gluino transport nor the start of any edge in a local field
has both of these parities. -/
def unusedSite (x : Lattice N) := fineSite x + unitStep 1 + unitStep 2

theorem unused_injective : Function.Injective (unusedSite (N:=N)) := by
  intro x y h
  exact site_injective (add_right_cancel (add_right_cancel h))

theorem unused_step (x y : Lattice N) (i : Fin 4) :
    unusedSite x + unitStep i ≠ unusedSite y := by
  unfold unusedSite
  rw [add_right_comm _ (unitStep 2),add_right_comm _ (unitStep 1)]
  exact fun h => site_odd y x i (add_right_cancel (add_right_cancel h))

theorem unused_parity (x y : Lattice N) (i : Fin 4) (hi : i = 1 ∨ i = 2) :
    unusedSite x i ≠ fineSite y i := by
  intro h
  have s : fineSite x i + 1 = fineSite y i := by
    rcases hi with rfl|rfl <;> simp [unusedSite,unitStep] at h
    · exact (add_zero _).symm.trans h
    exact (congrArg (· + (1:ZMod (N*2:ℕ+).val)) (add_zero (fineSite x 2))).symm.trans h
  have c := congrArg (ZMod.castHom (show 2 ∣ (N*2 : ℕ+).val from ⟨N.val,by simp [mul_comm]⟩) (ZMod 2)) s
  simp only [fineSite,map_add,map_natCast,map_one] at c
  push_cast at c
  rw [show (2:ZMod 2)=0 from rfl,zero_mul,zero_mul] at c
  exact absurd c (by decide)

theorem unused_root (x y : Lattice N) : fineSite y ≠ unusedSite x :=
  fun h => unused_parity x y 1 (.inl rfl) (congrFun h.symm 1)

theorem unused_neighbor (x y : Lattice N) (j : Fin 4) :
    fineSite y + unitStep j ≠ unusedSite x := by
  intro h
  obtain ⟨i,hi,hj⟩ : ∃ i : Fin 4, (i=1 ∨ i=2) ∧ i≠j := by
    by_cases e : 1 = j
    · exact ⟨2,.inr rfl,e ▸ (by decide : (2:Fin 4) ≠ 1)⟩
    exact ⟨1,.inl rfl,e⟩
  apply unused_parity x y i hi
  rw [← h,Pi.add_apply,unitStep,Pi.single_eq_of_ne hj,add_zero]

/-- Rotate a positive link in direction zero. -/
def move (x : Lattice N) (s : ℝ) := turnLink (N:=N*2) (unusedSite x,0) 0 s

theorem move_away (x : Lattice N) (s : ℝ) (U : GaugeField (N*2))
    {y : Lattice (N*2)} (h : y ≠ unusedSite x) (i : Fin 4) :
    move x s U (y,i) = U (y,i) :=
  Function.update_of_ne (show (y,i) ≠ (unusedSite x,(0:Fin 4)) from fun e => h (congrArg Prod.fst e)) ..

theorem move_other (x : Lattice N) (s : ℝ) (U : GaugeField (N*2))
    (y : Lattice (N*2)) {i : Fin 4} (h : i ≠ 0) :
    move x s U (y,i) = U (y,i) :=
  Function.update_of_ne (show (y,i) ≠ (unusedSite x,(0:Fin 4)) from fun e => h (congrArg Prod.snd e)) ..

theorem move_links (x : Lattice N) (s : ℝ) (U : GaugeField (N*2)) :
    fermionLinks (move x s U) = fermionLinks U := by
  funext ⟨y,j⟩
  unfold fermionLinks
  rw [move_away _ _ _ (unused_root x y),move_away _ _ _ (unused_neighbor x y j)]

theorem move_root_face (x : Lattice N) (s : ℝ) (U : GaugeField (N*2))
    (y : Lattice N) (i j : Fin 4) :
    plaquette (move x s U) (fineSite y) i j = plaquette U (fineSite y) i j := by
  unfold plaquette
  rw [move_away _ _ _ (unused_root x y),move_away _ _ _ (unused_neighbor x y i),
    move_away _ _ _ (unused_root x y),move_away _ _ _ (unused_neighbor x y j)]

theorem move_field (x : Lattice N) (s : ℝ) (U : GaugeField (N*2))
    (y : Lattice N) (m : Field) :
    latticeField y (move x s U) m = latticeField y U m := by
  cases m
  · rfl
  simp only [latticeField,fieldStrength,move_root_face]

theorem move_word (x : Lattice N) (s : ℝ) (U : GaugeField (N*2))
    {k : ℕ} (l : Fin k → Field) (y : Fin k → Lattice N) (Z : Matrix Field Field ℂ) :
    (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (y j) (move x s U) m).prod =
      (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (y j) U m).prod := by
  simp only [move_field]

theorem move_preserves (x : Lattice N) (s : ℝ) :
    MeasurePreserving (move x s) (gaugeMeasure (N*2)) (gaugeMeasure (N*2)) :=
  turnLink_preserves ..

theorem move_embedding (x : Lattice N) (s : ℝ) : MeasurableEmbedding (move x s) := by
  have i (t : ℝ) (U : GaugeField (N*2)) : move x (-t) (move x t U) = U := by
    rw [move,move,← turnLink_add,neg_add_cancel,turnLink_zero]
  exact (MeasurableEquiv.mk ⟨move x s,move x (-s),i s,fun U => by
    have := i (-s) U; rwa [neg_neg] at this⟩ (move_preserves x _).measurable
    (move_preserves x _).measurable).measurableEmbedding

theorem arc_size (s : ℝ) : size (arc 0 s)^2 = 2-2*Real.cos s := by
  have u := Wilson.trace_loss (arc 0 s)
  have z : (trace (arc 0 s).val).re = 2 * Real.cos s := by
    simp [arc,trace_fin_two,pauli]
    rw [← Complex.ofReal_cos,Complex.ofReal_re]
    ring
  linarith

theorem arc_choice {t : ℝ} (p : 0 < t) (h : 3*t ≤ 2) :
    ∃ s, size (arc 0 s) = 3*t := by
  refine ⟨Real.arccos (1-(3*t)^2/2),?_⟩
  apply (pow_left_inj₀ (show 0 ≤ size _ from norm_nonneg _) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [arc_size, Real.cos_arccos (by nlinarith) (by nlinarith)]
  ring

theorem move_first (x : Lattice N) (s : ℝ) (U : GaugeField (N*2)) :
    move x s U (unusedSite x,0) = arc 0 s * U (unusedSite x,0) :=
  Function.update_self ..

theorem move_forward (x : Lattice N) (s : ℝ) (U : GaugeField (N*2))
    {j : Fin 4} (h : j ≠ 0) :
    plaquette (move x s U) (unusedSite x) 0 j =
      arc 0 s * plaquette U (unusedSite x) 0 j := by
  unfold plaquette
  rw [move_first,move_other _ _ _ _ h,move_other _ _ _ _ h,
    move_away _ _ _ (unused_step x x j)]
  group

theorem move_backward (x : Lattice N) (s : ℝ) (U : GaugeField (N*2))
    {j : Fin 4} (h : j ≠ 0) :
    let y := unusedSite x - unitStep j
    plaquette (move x s U) y 0 j =
      plaquette U y 0 j * (U (y,j) * (arc 0 s)⁻¹ * (U (y,j))⁻¹) := by
  intro y
  have w : y + unitStep j = unusedSite x := sub_add_cancel ..
  have d : y ≠ unusedSite x := by
    intro q
    rw [q] at w
    exact unused_step x x j w
  unfold plaquette
  rw [move_away _ _ _ d,move_other _ _ _ _ h,move_other _ _ _ _ h,w,move_first]
  group

theorem move_untouched (x : Lattice N) (s : ℝ) (U : GaugeField (N*2))
    {y : Lattice (N*2)} {i j : Fin 4} (h : i < j)
    (a : i = 0 → y ≠ unusedSite x) (b : i = 0 → y + unitStep j ≠ unusedSite x) :
    plaquette (move x s U) y i j = plaquette U y i j := by
  have hj : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) h).ne'
  unfold plaquette
  rw [move_other _ _ _ _ hj,move_other _ _ _ _ hj]
  by_cases w : i = 0
  · rw [move_away _ _ _ (a w),move_away _ _ _ (b w)]
  rw [move_other _ _ _ _ w,move_other _ _ _ _ w]

/-- The six incident positive faces, all within the closed radius. -/
def smallAt (t : ℝ) (x : Lattice N) : Set (GaugeField (N*2)) :=
  {U | ∀ j : Fin 4, 0 < j →
    size (plaquette U (unusedSite x) 0 j) ≤ t ∧
    size (plaquette U (unusedSite x - unitStep j) 0 j) ≤ t}

theorem smallAt_unchanged {x y : Lattice N} (h : x ≠ y)
    (s t : ℝ) (U : GaugeField (N*2)) : move x s U ∈ smallAt t y ↔ U ∈ smallAt t y := by
  have m : unusedSite y ≠ unusedSite x := fun e => h (unused_injective e.symm)
  have eq (j : Fin 4) (j0 : 0 < j) :
      plaquette (move x s U) (unusedSite y-unitStep j) 0 j =
        plaquette U (unusedSite y-unitStep j) 0 j := by
    apply move_untouched _ _ _ j0
    · exact fun _ e => unused_step x y j (eq_sub_iff_add_eq.mp e.symm)
    exact fun _ => by rw [sub_add_cancel]; exact m
  unfold smallAt
  simp only [Set.mem_setOf_eq]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro j0
  rw [eq j j0,move_untouched _ _ _ j0 (fun _ => m) (fun _ => unused_step y x j)]

theorem move_leaves {s t : ℝ} (p : 0 < t) (v : size (arc 0 s) = 3*t)
    (x : Lattice N) {U : GaugeField (N*2)} (w : U ∈ smallAt t x) :
    move x s U ∉ smallAt t x := by
  intro h
  have z := (h 1 (by decide)).1
  rw [move_forward _ _ _ (by decide)] at z
  have a := (w 1 (by decide)).1
  have e := size_mul (arc 0 s * plaquette U (unusedSite x) 0 1)
    (plaquette U (unusedSite x) 0 1)⁻¹
  rw [mul_inv_cancel_right,v,size_inv] at e
  linarith

theorem smallAt_closed (t : ℝ) (x : Lattice N) : IsClosed (smallAt t x) := by
  have k (y : Lattice (N*2)) (j : Fin 4) :
      IsClosed {U : GaugeField (N*2) | size (plaquette U y 0 j) ≤ t} :=
    isClosed_le (((continuous_subtype_val.comp (plaquette_continuous y 0 j)).sub
      continuous_const).norm) continuous_const
  have a : smallAt t x =
      ⋂ j : Fin 4, ⋂ _ : 0 < j,
        {U : GaugeField (N*2) | size (plaquette U (unusedSite x) 0 j) ≤ t} ∩
        {U : GaugeField (N*2) | size (plaquette U (unusedSite x - unitStep j) 0 j) ≤ t} := by
    ext U; simp only [smallAt,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_inter_iff]
  rw [a]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => (k _ j).inter (k _ j)

theorem hard_smallAt {U : GaugeField (N*2)} {t : ℝ} (h : U ∈ hardSet _ t)
    (x : Lattice N) : U ∈ smallAt t x := by
  have e := (hard_condition U t).mp h
  exact fun j hj => ⟨e _ _ _ hj.ne,e _ _ _ hj.ne⟩

theorem move_radius {s t : ℝ} (v : size (arc 0 s) = 3*t) (x : Lattice N)
    {U : GaugeField (N*2)} (w : U ∈ smallAt t x) :
    move x s U ∈ smallAt (4*t) x := by
  intro j hj
  have a := move_backward x s U hj.ne'
  change size _ ≤ _ ∧ size _ ≤ _
  rw [move_forward _ _ _ hj.ne',a]
  constructor
  · refine (size_mul ..).trans ?_
    rw [v]
    linarith only [(w j hj).1]
  refine (size_mul ..).trans ?_
  rw [size_conj,size_inv,v]
  linarith only [(w j hj).2]

end
end Paper.Occupied
