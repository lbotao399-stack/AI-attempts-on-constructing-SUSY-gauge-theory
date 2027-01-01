import AxialCurrent.Coefficient

/-! A vanishing physical doublet would force both mass labels to be constant in space and time. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open TraceSpin
namespace AxialCurrent

variable {T : Theory}

theorem scale_pos (hf : Fields T) (hr : Relativity T) (inj : FieldInjective T)
    (sp : ChargeSpinT T) (ca : ChargeActionT T) (al : LabelAlgebraT T)
    (act : ∃ α V, T.δ α V ≠ 0 ∨ T.δb α V ≠ 0) : 0 < T.a := by
  by_contra z
  obtain ⟨α,V,v⟩ := act
  have t := variations_zero hf hr inj sp ca al (not_lt.mp z) α
  rcases v with v | v
  · exact v (by rw [t.1]; rfl)
  · exact v (by rw [t.2]; rfl)

theorem both_killed (al : LabelAlgebraT T) (a : 0 < T.a) (V : T.L)
    (u : ∀ i, T.δ i V = 0) (b : ∀ i, T.δb i V = 0) (μ) : T.der μ V = 0 := by
  refine comp_eq (X := fun ν => T.der ν V) (Y := fun _ => 0) (fun i l => ?_) μ
  have d := al.mixed i l V
  rw [b,u,map_zero,map_zero,add_zero] at d
  have e := (smul_eq_zero.mp d.symm).resolve_left (Complex.ofReal_ne_zero.mpr a.ne')
  simpa only [Theory.dd,LinearMap.sum_apply,LinearMap.smul_apply,smul_zero,
    Finset.sum_const_zero] using e

theorem physical_active (al : LabelAlgebraT T) (a : 0 < T.a)
    (m : MirrorT T) (ch : ∀ i, T.δb i T.φ = 0)
    (ss : ∀ V, T.star (T.star V) = V)
    (sv : ∀ i V, T.star (T.δ i V) = T.δb i (T.star (T.par V)))
    (u : T.par T.φ = T.φ) (v : T.par T.φb = T.φb)
    (law : Dotted T T.lamb)
    (live : (∀ μ, T.der μ T.φ = 0) → (∀ μ, T.der μ T.φb = 0) → False) :
    T.lamb 1 ≠ 0 := by
  intro dead
  have b (i) : T.δb i T.φb = 0 := by
    change T.lamb i = 0
    fin_cases i
    · have w := (highest law).2.2.2
      rw [dead,map_zero] at w
      exact neg_eq_zero.mp w.symm
    · exact dead
  obtain ⟨c,nc,e⟩ := m.φ
  have zero {V : T.L} (h : T.star V = 0) : V = 0 := by rw [← ss V,h,map_zero]
  apply live
  · refine both_killed al a _ (fun i => zero ?_) ch
    rw [sv,u,e,map_smul,b,smul_zero]
  · refine both_killed al a _ (fun i => zero ?_) b
    rw [sv,v]
    have q := ch i
    rw [← ss T.φ,e,LinearMap.map_smulₛₗ,map_smul] at q
    exact (smul_eq_zero.mp q).resolve_left ((map_ne_zero (starRingEnd ℂ)).mpr nc)

end AxialCurrent

#print axioms AxialCurrent.scale_pos
#print axioms AxialCurrent.both_killed
#print axioms AxialCurrent.physical_active
