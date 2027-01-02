import Su2Exchange.Criterion

/-! The actual factor-three forest uses only free coordinates, never a solved link. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Schur XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}

/-- An edge of the ordered tree is specified by its preceding coordinates,
the direction, and the position on the segment. -/
def cursor (u : Site 3) : Fin 4 → Fin 3 → Site 3
  | 0, i => (i,0,0,0)
  | 1, i => (u.1,i,0,0)
  | 2, i => (u.1,u.2.1,i,0)
  | 3, i => (u.1,u.2.1,u.2.2.1,i)

def stem (x : Site n) (u : Site 3) (μ : Fin 4) (i : Fin 3) : Link (n*3) :=
  (cells n (x,cursor u μ i),μ)

theorem cursor_segment (u : Site 3) (μ : Fin 4) : segment μ (cursor u μ) := by
  constructor
  · intro i
    fin_cases μ <;> rfl
  intro i j ν h
  fin_cases μ <;> fin_cases ν <;> first | rfl | exact (h rfl).elim

theorem stem_free (x : Site n) (u : Site 3) (μ : Fin 4) (i : Fin 3) (hi : i ≠ 2) :
    stem x u μ i ∉ Set.range (solved (n:=n)) := by
  rintro ⟨⟨y,ν⟩,he⟩
  change (cells n (y,axis ν 2),ν) = (cells n (x,cursor u μ i),μ) at he
  obtain ⟨hs,rfl⟩ := Prod.mk.inj he
  have heq := (Prod.mk.inj ((cells n).injective hs)).2
  have hz := congrArg (fun v => coord v ν) heq.symm
  exact hi (by simpa only [axis_self,(cursor_segment u ν).1] using hz)

def twig (x : Site n) (u : Site 3) (μ : Fin 4) (i : Fin 3) (hi : i ≠ 2) : Free n :=
  ⟨stem x u μ i,stem_free x u μ i hi⟩

def OnTree (e : Free n) : Prop :=
  ∃ x u μ i, ∃ hi : i ≠ 2, e = twig x u μ i hi

open Classical in
def forest (n : ℕ) := univ.filter (OnTree (n:=n))

open Classical in
theorem on_forest (x : Site n) (u : Site 3) (μ : Fin 4) (i : Fin 3) (hi : i ≠ 2) :
    twig x u μ i hi ∈ forest n :=
  mem_filter.mpr ⟨mem_univ _,x,u,μ,i,hi,rfl⟩

end XuGap.Su2Construction.Exchange
end

/-! The original transport depends only on the forest. Its based gauge rotation sets every forest link to the identity. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Schur XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}

theorem constrained_leg {V W : Config n} {w v : Block.Fiber n}
    (h : ∀ e ∈ forest n, w e = v e) (x : Site n) (u : Site 3) (μ : Fin 4) (i : Fin 3) :
    leg (rebuild V w) x μ (cursor u μ) i = leg (rebuild W v) x μ (cursor u μ) i := by
  have he (j : Fin 3) (hj : j ≠ 2) :
      rebuild V w (cells n (x,cursor u μ j),μ) = rebuild W v (cells n (x,cursor u μ j),μ) := by
    change rebuild V w (twig x u μ j hj).val = rebuild W v (twig x u μ j hj).val
    rw [rebuild_free,rebuild_free,h _ (on_forest _ _ _ _ _)]
  simp only [leg,he 0 (by decide),he 1 (by decide)]

theorem same_frame {w v : Block.Fiber n} (h : ∀ e ∈ forest n, w e = v e) (V W : Config n) :
    transport (rebuild V w) = transport (rebuild W v) := by
  funext y
  obtain ⟨⟨x,u⟩,rfl⟩ := (cells n).surjective y
  rw [transport_tree,transport_tree,tree,tree]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (constrained_leg h x u 0 u.1) (constrained_leg h x u 1 u.2.1))
    (constrained_leg h x u 2 u.2.2.1)) (constrained_leg h x u 3 u.2.2.2)

theorem based (U : Config (n*3)) : roots (transport U) = 1 := by
  funext x
  rw [roots,transport_tree,tree_root]
  rfl

theorem increment (U : Config (n*3)) (x : Site n) (u : Site 3) (μ : Fin 4)
    (i j : Fin 3) (h : i.val+1 = j.val) :
    tree U x (cursor u μ j) = tree U x (cursor u μ i) * U (stem x u μ i) := by
  have h' : (i=0 ∧ j=1) ∨ (i=1 ∧ j=2) := by omega
  rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases μ <;>
    simp only [cursor,tree,stem,leg,if_true,if_false,zero_ne_one,one_ne_zero,
      show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,mul_one,one_mul,mul_assoc] <;> rfl

variable [NeZero n]

theorem unit_stem (U : Config (n*3)) (x : Site n) (u : Site 3) (μ : Fin 4)
    (i : Fin 3) (hi : i ≠ 2) :
    SeaRoots.gauge (transport U) U (stem x u μ i) = 1 := by
  let j : Fin 3 := ⟨i.val+1,by omega⟩
  have h := (leg_step x (cursor_segment u μ) i j rfl).1
  change transport U (cells n (x,cursor u μ i)) * U (stem x u μ i) *
      (transport U (advance (cells n (x,cursor u μ i)) μ))⁻¹ = 1
  rw [h,transport_tree,transport_tree,increment U x u μ i j rfl,mul_inv_cancel]

theorem unit_forest (U : Config (n*3)) (e : Free n) (he : e ∈ forest n) :
    SeaRoots.gauge (transport U) U e.val = 1 := by
  classical
  obtain ⟨x,u,μ,i,hi,rfl⟩ := (mem_filter.mp he).2
  exact unit_stem U x u μ i hi

theorem same_hard_products (U : Config (n*3)) :
    path (SeaRoots.gauge (transport U) U) = path U := by
  rw [path_gauge,based]
  funext e
  simp [SeaRoots.gauge]

end XuGap.Su2Construction.Exchange
end

/-! Separate the integrated tree variables from the remaining independent Haar coordinates. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Schur XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}

abbrev Trunk (n : ℕ) := {e : Free n // e ∈ forest n}
abbrev Remaining (n : ℕ) := {e : Free n // e ∉ forest n}

def branches (n : ℕ) : Block.Fiber n ≃ᵐ (Trunk n → SU2) × (Remaining n → SU2) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ => SU2) (fun e => e ∈ forest n)

def attach (y : Remaining n → SU2) := (branches n).symm (1,y)

theorem attach_unit (y : Remaining n → SU2) {e : Free n} (he : e ∈ forest n) :
    attach y e = 1 :=
  congrArg (fun z => z.1 ⟨e,he⟩) ((branches n).apply_symm_apply (1,y))

theorem attach_free (y : Remaining n → SU2) (e : Remaining n) :
    attach y e.val = y e :=
  congrArg (fun z => z.2 e) ((branches n).apply_symm_apply (1,y))

theorem attach_continuous (n : ℕ) : Continuous (attach (n:=n)) := by
  apply continuous_pi
  intro e
  by_cases he : e ∈ forest n
  · simp_rw [fun y => attach_unit y he]
    exact continuous_const
  simp_rw [fun y => attach_free y ⟨e,he⟩]
  exact continuous_apply _

def productHaar (J : Type) [Fintype J] : Measure (J → SU2) :=
  Measure.pi fun _ => gaugeHaar

instance probabilityHaar (J : Type) [Fintype J] :
    IsProbabilityMeasure (productHaar J) := by
  unfold productHaar
  infer_instance

theorem branch_preserves (n : ℕ) :
    MeasurePreserving (branches n) (fiberHaar n)
      ((productHaar (Trunk n)).prod (productHaar (Remaining n))) :=
  by
    convert measurePreserving_piEquivPiSubtypeProd (fun _ => gaugeHaar) (fun e => e ∈ forest n)
      using 1
    unfold productHaar
    congr 2
    apply Subsingleton.elim

def frameOf (V : Config n) (z : Trunk n → SU2) :=
  transport (rebuild V ((branches n).symm (z,1)))

theorem original_frame (V : Config n) (w : Block.Fiber n) :
    frameOf V ((branches n) w).1 = transport (rebuild V w) := by
  apply same_frame
  intro e he
  exact congrArg (fun z => z.1 ⟨e,he⟩)
    ((branches n).apply_symm_apply (((branches n) w).1,1))

theorem frame_measurable (V : Config n) : Measurable (frameOf V) := by
  have hb : Measurable (fun w => rebuild V w) :=
    (coordinates n).symm.measurable.comp (measurable_id.prodMk measurable_const)
  exact (transport_continuous n).measurable.comp (hb.comp
    ((branches n).symm.measurable.comp (measurable_id.prodMk measurable_const)))

end XuGap.Su2Construction.Exchange
end
