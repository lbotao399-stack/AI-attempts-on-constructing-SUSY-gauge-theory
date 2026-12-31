import AxialCurrent.Alternating
import TraceSpin.Doublet

/-! A nonzero physical mass variation fixes one coefficient simultaneously for both components. -/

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
open LatticeDag.RingSplit.FreeModel Recon.Free Recon.Free.Tab
namespace AxialCurrent

variable {T : Theory} {F : Frame freeM T}

theorem proportional (fr : F.Free3)
    {X Y : Fin 2 → T.L} (d : Dotted T Y) (m : Y 1 ∈ T.dim 7)
    (d' : Dotted T X) (mx : X 1 ∈ T.dim 7) (nx : X 1 ≠ 0) :
    ∃ t : ℂ, ∀ i, Y i = t • X i := by
  obtain ⟨e,he⟩ := fr.same 7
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
  have all (i) : Y i = t • X i := by
    fin_cases i
    · have h := congrArg (T.rot (1,Sl2.wl)) eq
      rw [map_smul,(highest d).2.2.2,(highest d').2.2.2,smul_neg] at h
      exact neg_injective h
    · exact eq
  exact ⟨t,all⟩

theorem lamb_spin (s : ChargeSpinT T) (b : ∀ g, T.rot g T.φb = T.φb) : Dotted T T.lamb := by
  intro A B i
  simp only [Theory.lamb,s.spinb,b]

theorem first_law (fr : F.Free3) (s : AnswerSpin T) (z : answer T 1 1 1 = 0)
    (d : rem T 1 ∈ T.dim 7) (b : Dotted T T.lamb)
    (m : T.lamb 1 ∈ T.dim 7) (n : T.lamb 1 ≠ 0) :
    ∃ r : ℂ, ∀ i j k, T.δ i (T.bi T.R j k) = T.bi (fun μ => T.J μ i) j k -
      (4*r/3*eps i j) • T.lamb k := by
  obtain ⟨t,h⟩ := proportional fr (rem_spin s z) d b m n
  refine ⟨-3*t/4,fun i j k => ?_⟩
  have q := alternate s z j k i
  rw [answer,TraceSpin.j,h] at q
  linear_combination (norm := module) q

end AxialCurrent

#print axioms AxialCurrent.proportional
#print axioms AxialCurrent.lamb_spin
#print axioms AxialCurrent.first_law
