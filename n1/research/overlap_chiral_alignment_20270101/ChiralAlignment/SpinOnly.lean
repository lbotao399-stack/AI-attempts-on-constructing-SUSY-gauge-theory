import MassScalar.Fixed
import AxialCurrent.Early

/-! The rotation comparisons of ChargeSquare suffice for the scalar and the single spin component. Adapted from MassScalar.Weights, MassScalar.Fixed and AxialCurrent.Coefficient. -/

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
open AxialCurrent
namespace ChiralAlignment

open MassScalar
variable {T : Theory} {P : Programme} {E : Euclid P} {n : Names}

theorem lifted (fr : ChargeSquare.RotationData T) (ro : LabelRotations T)
    {v : T.L} (dim : v ∈ T.dim 7)
    {a b c : SL2 × SL2} (u : IsLift 3 2 a) (w : IsLift 1 0 b) (z : IsLift 3 0 c)
    (ha : T.rot a v = v) (hb : T.rot b v = v) (hc : T.rot c v = v)
    (g : SL2 × SL2) : T.rot g v = v := by
  have torus (l r) : (Sl2.dg l, Sl2.dg r) ∈ fixed T v := by
    rw [lift_a u] at ha
    rw [lift_b w] at hb
    change T.rot (Sl2.dg l, Sl2.dg r) v = v
    simpa using ChargeSquare.weight_of_rotation fr ro dim (l := 0) (r := 0) (by decide)
      (by simpa using ha) (by simpa using hb) l r
  exact gen_top torus (lift_c z).1 (lift_c z).2 hc g

theorem positive_scalar (l : LatticeRotations E) (s : Selection P.R)
    (B : Built s.S (E.G s) (E.o s) (P.limit s)) (named : Named P n)
    (k : LatticeDag.Xi.PlusName n) (d : n.φ ∈ Label.dim 6)
    (f : ChargeSquare.RotationData (P.limit s).T) (g : SL2 × SL2) :
    (P.limit s).T.rot g (P.limit s).T.φ = (P.limit s).T.φ := by
  have dim : (P.limit s).T.φ ∈ (P.limit s).T.dim 7 := by
    apply (B.spaces.dim_mono (show 6 ≤ 7 by decide))
    rw [B.dim]
    exact ⟨_, d, (named s).φ⟩
  have fixed_at {ρ σ : Fin 4} (h : ρ ≠ σ) {κ : SL2 × SL2} (u : IsLift ρ σ κ) :
      (P.limit s).T.rot κ (P.limit s).T.φ = (P.limit s).T.φ := by
    rw [← (named s).φ, read_action l s B h u, plus_name k h]
  obtain ⟨a, ha⟩ := exists_lift (show (3 : Fin 4) ≠ 2 by decide)
  obtain ⟨b, hb⟩ := exists_lift (show (1 : Fin 4) ≠ 0 by decide)
  obtain ⟨c, hc⟩ := exists_lift (show (3 : Fin 4) ≠ 0 by decide)
  exact lifted f B.rotations dim ha hb hc (fixed_at (by decide) ha)
    (fixed_at (by decide) hb) (fixed_at (by decide) hc) g

open LatticeDag.RingSplit.FreeModel Recon.Free Recon.Free.Tab

theorem single (fr : ChargeSquare.RotationData T)
    {X Y : Fin 2 → T.L} (d : Dotted T Y) (m : Y 1 ∈ T.dim 7)
    (d' : Dotted T X) (mx : X 1 ∈ T.dim 7) (nx : X 1 ≠ 0) :
    ∃ t : ℂ, Y 1 = t • X 1 := by
  obtain ⟨e,he⟩ := fr 7
  obtain ⟨a,ha⟩ := at_frame e he d m
  obtain ⟨b,hb⟩ := at_frame e he d' mx
  have bn : b ≠ 0 := by
    intro k
    rw [k,zero_smul,← map_zero (inc 7), ←map_zero e] at hb
    have z : X 1 = 0 := congrArg Subtype.val (e.injective (inc_inj hb))
    exact nx z
  let t := a/b
  have eq : Y 1 = t • X 1 := by
    have v : e ⟨Y 1,m⟩ = e (t • ⟨X 1,mx⟩) := by
      apply inc_inj (N := 7)
      rw [map_smul,map_smul,ha,hb,smul_smul,div_mul_cancel₀ _ bn]
    exact congrArg Subtype.val (e.injective v)
  exact ⟨t,eq⟩

theorem line (f : ChargeSquare.RotationData T) {p m : T.L} (s : ChargeSpinT T)
    (sc : ∀ g, T.rot g p = p) (sb : ∀ g, T.rot g m = m)
    (dp : T.δb 1 p ∈ T.dim 7) (dm : T.δb 1 m ∈ T.dim 7)
    (r : ∀ z : ℂ, T.δb 1 m ≠ z • T.δb 1 p) :
    (∀ i, T.δb i p = 0) ∧ T.δb 1 m ≠ 0 := by
  have z : T.δb 1 p = 0 := by
    by_contra n
    have d : Dotted T (fun i => T.δb i m) := by
      intro A B i
      simp only [s.spinb,sb]
    have e : Dotted T (fun i => T.δb i p) := by
      intro A B i
      simp only [s.spinb,sc]
    obtain ⟨t,k⟩ := single f d dm e dp n
    exact r t k
  have e : Dotted T (fun i => T.δb i p) := by
    intro A B i
    simp only [s.spinb,sc]
  refine ⟨?_, by simpa only [zero_smul] using r 0⟩
  intro i
  fin_cases i
  · have w := (highest e).2.2.2
    simpa [z] using w.symm
  · exact z

end ChiralAlignment

#print axioms ChiralAlignment.lifted
#print axioms ChiralAlignment.positive_scalar
#print axioms ChiralAlignment.single
#print axioms ChiralAlignment.line
