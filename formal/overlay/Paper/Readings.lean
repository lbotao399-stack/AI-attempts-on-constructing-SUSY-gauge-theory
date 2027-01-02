import Paper.Retained
import Paper.Observables

/-! # The four transports and six oriented plaquettes at each matter site

Reserve one fine link for each prescribed matrix and integrate all the others.
Even the full field-strength sources are then constant in the inner integral.
The product law is the one before any weight is applied. -/

namespace Paper.Readings
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {N : ℕ+}

/-- The diagonal entries record transports, the strict upper triangle
records oriented field-strength plaquettes. -/
abbrev Slot (N : ℕ+) := Lattice N × {p : Fin 4 × Fin 4 // p.1 ≤ p.2}
abbrev Data (N : ℕ+) := Slot N → SU2
abbrev prior (N : ℕ+) : Measure (Data N) := Measure.pi (fun _ => haar)

theorem slot_count (N : ℕ+) : Fintype.card (Slot N) = 10*N.val^4 := by
  unfold Slot Lattice
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,mul_comm]
  congr 1

/-- Each equation determines exactly one fine link. -/
def edge (p : Slot N) : Lattice (N*2) × Fin 4 :=
  (fineSite p.1 + unitStep p.2.val.1, p.2.val.2)

theorem neighbor_eq {x y : Lattice N} {i j : Fin 4}
    (h : fineSite x + unitStep i = fineSite y + unitStep j) :
    x = y ∧ i = j := by
  by_cases e : i = j
  · subst j
    exact ⟨site_injective (add_right_cancel h),rfl⟩
  have k := congrFun h i
  simp only [fineSite,unitStep,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne e,add_zero] at k
  have c := congrArg (ZMod.castHom (show 2 ∣ (N*2 : ℕ+).val from
    ⟨N.val,by simp [mul_comm]⟩) (ZMod 2)) k
  simp only [map_add,map_one,map_natCast] at c
  push_cast at c
  rw [show (2:ZMod 2)=0 from rfl,zero_mul,zero_mul] at c
  exact absurd c (by decide)

theorem edge_injective : Function.Injective (edge (N:=N)) := by
  rintro ⟨x,⟨⟨i,j⟩,a⟩⟩ ⟨y,⟨⟨k,l⟩,b⟩⟩ h
  obtain ⟨rfl,rfl⟩ := neighbor_eq (congrArg Prod.fst h)
  have f : j = l := congrArg Prod.snd h
  subst l
  rfl

/-- The two remaining factors in a prescribed transport or plaquette.
Neither reads any link overwritten by another equation. -/
def left (U : GaugeField (N*2)) (p : Slot N) : SU2 :=
  U (fineSite p.1,p.2.val.1)

def right (U : GaugeField (N*2)) (p : Slot N) : SU2 :=
  if p.2.val.1 = p.2.val.2 then 1 else
    (U (fineSite p.1,p.2.val.2) * U (fineSite p.1 + unitStep p.2.val.2,p.2.val.1))⁻¹

def read (U : GaugeField (N*2)) : Data N :=
  fun p => left U p * U (edge p) * right U p

/-- Insert the ten readings per site and leave all other links alone. -/
def fill (V : Data N) (U : GaugeField (N*2)) : GaugeField (N*2) :=
  Function.extend edge (fun p => (left U p)⁻¹ * V p * (right U p)⁻¹) U

theorem at_edge (V : Data N) (U : GaugeField (N*2)) (p : Slot N) :
    fill V U (edge p) = (left U p)⁻¹ * V p * (right U p)⁻¹ :=
  edge_injective.extend_apply _ _ p

theorem at_root (V : Data N) (U : GaugeField (N*2)) (x : Lattice N) (i : Fin 4) :
    fill V U (fineSite x,i) = U (fineSite x,i) := by
  apply Function.extend_apply'
  rintro ⟨p,e⟩
  exact site_odd x p.1 p.2.val.1 (congrArg Prod.fst e)

theorem below_diagonal (V : Data N) (U : GaugeField (N*2)) (x : Lattice N)
    {i j : Fin 4} (h : i < j) :
    fill V U (fineSite x + unitStep j,i) = U (fineSite x + unitStep j,i) := by
  apply Function.extend_apply'
  rintro ⟨p,e⟩
  have l := (neighbor_eq (congrArg Prod.fst e)).2
  have m : p.2.val.2 = i := congrArg Prod.snd e
  have b : j ≤ i := l ▸ m ▸ p.2.property
  exact not_le_of_gt h b

theorem left_fill (V : Data N) (U : GaugeField (N*2)) (p : Slot N) :
    left (fill V U) p = left U p := at_root ..

theorem right_fill (V : Data N) (U : GaugeField (N*2)) (p : Slot N) :
    right (fill V U) p = right U p := by
  unfold right
  rw [at_root]
  split
  · rfl
  next e => rw [below_diagonal V U p.1 (lt_of_le_of_ne p.2.property e)]

theorem read_fill (V : Data N) (U : GaugeField (N*2)) : read (fill V U) = V := by
  funext p
  unfold read
  rw [left_fill,right_fill,at_edge]
  group

theorem fill_read (U : GaugeField (N*2)) : fill (read U) U = U := by
  funext i
  by_cases h : ∃ p, edge p = i
  · obtain ⟨p,rfl⟩ := h
    rw [at_edge]
    unfold read
    group
  exact Function.extend_apply' _ _ i h

theorem fill_fill (V W : Data N) (U : GaugeField (N*2)) : fill V (fill W U) = fill V U := by
  funext i
  by_cases h : ∃ p, edge p = i
  · obtain ⟨p,rfl⟩ := h
    rw [at_edge,at_edge,left_fill,right_fill]
  simp only [fill,Function.extend_apply' _ _ i h]

theorem on_diagonal (U : GaugeField (N*2)) (x : Lattice N) (i : Fin 4) :
    read U (x,⟨(i,i),le_rfl⟩) = fermionLinks U (x,i) := by
  simp [read,left,right,edge,fermionLinks]

theorem above_diagonal (U : GaugeField (N*2)) (x : Lattice N)
    {i j : Fin 4} (h : i < j) :
    read U (x,⟨(i,j),h.le⟩) = plaquette U (fineSite x) i j := by
  simp [read,left,right,edge,h.ne,plaquette]

theorem same_links {U W : GaugeField (N*2)} (h : read U = read W) :
    fermionLinks U = fermionLinks W := by
  funext ⟨x,i⟩
  rw [← on_diagonal,← on_diagonal,h]

theorem same_face {U W : GaugeField (N*2)} (h : read U = read W)
    (x : Lattice N) (i j : Fin 4) :
    plaquette U (fineSite x) i j = plaquette W (fineSite x) i j := by
  rcases lt_trichotomy i j with e|e|e
  · rw [← above_diagonal U x e,← above_diagonal W x e,h]
  · subst j
    simp [plaquette]
  have a (Y : GaugeField (N*2)) :
      plaquette Y (fineSite x) i j = (plaquette Y (fineSite x) j i)⁻¹ := by
    simp [plaquette]
  rw [a,a W,← above_diagonal U x e,← above_diagonal W x e,h]

theorem same_field {U W : GaugeField (N*2)} (h : read U = read W)
    (x : Lattice N) (m : Field) : latticeField x U m = latticeField x W m := by
  cases m
  · rfl
  simp only [latticeField,fieldStrength,same_face h]

/-- Invariance of the complete source coefficient, with the original
word order, mixing matrix, two-link hops, and coincident insertions. -/
theorem same_coefficient {U W : GaugeField (N*2)} (h : read U = read W)
    (Z : Matrix Field Field ℂ) {k : ℕ} (l : Fin k → Field) (y : Fin k → Lattice N) :
    berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) *
        (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (y j) U m).prod) =
    berezin (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks W)) *
        (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (y j) W m).prod) := by
  simp only [same_field h,same_links h]

theorem left_continuous (p : Slot N) : Continuous (fun U => left U p) :=
  continuous_apply _

theorem right_continuous (p : Slot N) : Continuous (fun U => right U p) := by
  unfold right
  split
  · exact continuous_const
  fun_prop

theorem read_continuous : Continuous (read (N:=N)) := by
  refine continuous_pi fun p => ?_
  exact ((left_continuous p).mul (continuous_apply _)).mul (right_continuous p)

theorem fill_continuous : Continuous (Function.uncurry (fill (N:=N))) := by
  refine continuous_pi fun i => ?_
  by_cases h : ∃ p, edge p = i
  · obtain ⟨p,rfl⟩ := h
    simp only [Function.uncurry,at_edge]
    exact (((left_continuous p).comp continuous_snd).inv.mul
      ((continuous_apply p).comp continuous_fst)).mul ((right_continuous p).comp continuous_snd).inv
  simp only [Function.uncurry,fill,Function.extend_apply' _ _ i h]
  exact (continuous_apply _).comp continuous_snd

/-- For fixed U the ten values can be sampled independently by translating
the ten link variables. -/
def sample (V : Data N) (U : GaugeField (N*2)) : Data N :=
  fun p => left U p * (V p * U (edge p)) * right U p

theorem sample_continuous : Continuous (Function.uncurry (sample (N:=N))) := by
  refine continuous_pi fun p => ?_
  exact (((left_continuous p).comp continuous_snd).mul
    (((continuous_apply p).comp continuous_fst).mul ((continuous_apply (edge p)).comp continuous_snd))).mul
      ((right_continuous p).comp continuous_snd)

theorem sample_fixed (U : GaugeField (N*2)) :
    MeasurePreserving (fun V => sample V U) (prior N) (prior N) := by
  exact measurePreserving_pi (fun _ => haar) (fun _ => haar)
    (f:=fun p u => left U p * (u * U (edge p)) * right U p) fun p =>
    (haar_right _).comp ((measurePreserving_mul_left haar _).comp (haar_right _))

theorem fill_sample (V : Data N) :
    MeasurePreserving (fun U => fill (sample V U) U) (gaugeMeasure (N*2)) (gaugeMeasure (N*2)) := by
  let A : GaugeField (N*2) := Function.extend edge V (fun _ => 1)
  have m : (fun U => fill (sample V U) U) = fun U => A * U := by
    funext U i
    by_cases h : ∃ p, edge p = i
    · obtain ⟨p,rfl⟩ := h
      simp only [at_edge,Pi.mul_apply,A,edge_injective.extend_apply,sample]
      group
    simp only [fill,A,Pi.mul_apply,Function.extend_apply' _ _ i h,one_mul]
  rw [m]
  exact measurePreserving_pi (fun _ => haar) (fun _ => haar)
    (f:=fun i u => A i * u) fun i => measurePreserving_mul_left haar (A i)

/-- The simultaneous substitution preserves the fine product Haar law.
The proof integrates in the two orders before removing the auxiliary variables. -/
theorem law : MeasurePreserving (Function.uncurry (fill (N:=N)))
    ((prior N).prod (gaugeMeasure (N*2))) (gaugeMeasure (N*2)) := by
  have m := (fill_continuous (N:=N)).measurable
  refine ⟨m,?_⟩
  ext s hs
  let S := Function.uncurry (fill (N:=N)) ⁻¹' s
  let T := {a : Data N × GaugeField (N*2) | fill (sample a.1 a.2) a.2 ∈ s}
  have hT : MeasurableSet T := by
    have t := (sample_continuous (N:=N)).prodMk continuous_snd
    exact (m.comp t.measurable) hs
  rw [Measure.map_apply m hs,Measure.prod_apply_symm (m hs)]
  calc
    _ = ((prior N).prod (gaugeMeasure (N*2))) T := by
      rw [Measure.prod_apply_symm hT]
      apply lintegral_congr
      intro U
      exact ((sample_fixed U).measure_preimage (s:=(fun V => (V,U)) ⁻¹' S)
        (((measurable_id.prodMk measurable_const) (m hs)).nullMeasurableSet)).symm
    _ = _ := by
      rw [Measure.prod_apply hT]
      have e (V : Data N) :
          gaugeMeasure (N*2) (Prod.mk V ⁻¹' T) = gaugeMeasure (N*2) s :=
        (fill_sample V).measure_preimage hs.nullMeasurableSet
      simp only [e,lintegral_const,measure_univ,mul_one]

/-- All ten SU(2) matrices per site are independent Haar variables
before the action and the gluino coefficient are inserted. -/
theorem projection : MeasurePreserving (read (N:=N)) (gaugeMeasure (N*2)) (prior N) := by
  refine ⟨read_continuous.measurable,?_⟩
  have h := law (N:=N)
  rw [← h.map_eq,Measure.map_map read_continuous.measurable h.measurable]
  have e : read ∘ Function.uncurry (fill (N:=N)) = Prod.fst := by
    funext ⟨V,U⟩
    exact read_fill V U
  rw [e]
  exact measurePreserving_fst.map_eq

theorem disintegrate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : GaugeField (N*2) → E} (h : Integrable F (gaugeMeasure (N*2))) :
    (∫ U, F U ∂gaugeMeasure (N*2)) =
    ∫ V, ∫ U, F (fill V U) ∂gaugeMeasure (N*2) ∂prior N := by
  have m := law (N:=N)
  have i := (m.integrable_comp h.aestronglyMeasurable).mpr h
  refine Eq.trans ?_ (integral_prod _ i)
  have hm := h.aestronglyMeasurable
  rw [← m.map_eq] at hm
  have e := integral_map m.measurable.aemeasurable hm
  rw [m.map_eq] at e
  exact e

end
end Paper.Readings
