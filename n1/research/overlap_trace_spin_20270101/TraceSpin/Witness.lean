import TraceSpin.Conserved
import MassScalar.Early

/-! Work at the coefficients carried by the three equations, before invoking the choice of numbers. The charge existence argument follows ChargeSquare.implement. Its chosen charges do not depend on a number in the statement of ChargeActionT. -/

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
namespace TraceSpin

variable {P : Programme} {E : Euclid P}

theorem at_witness (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (words : SeparatedWords P E) (ward : EuclideanWard P) (stress : StressWard P)
    (cs : CurrentSpin P) (sp : ChargeSpin P) (s : Selection P.R) (e : EnergyZero (P.limit s).T)
    {a : ℝ} {r : ℂ} (h : ThreeT (withNumbers (P.limit s).T a r 0)) :
    let T := (P.limit s).T
    ChargeSquare.MixedAt (withNumbers T a r 0) ∧
      (∀ i μ V, T.δ i (T.der μ V) = T.der μ (T.δ i V)) ∧
      (∀ i μ V, T.δb i (T.der μ V) = T.der μ (T.δb i V)) ∧
      ∀ μ ν V, T.der μ (T.der ν V) = T.der ν (T.der μ V) := by
  obtain ⟨q,j,ω,hq,hj,hw,L⟩ := exists_local l c ch words s
  have onto := (built l c ch s).onto
  have w := ward s onto e q j ω hq hj hw
  have z := stress s onto e q j ω hq hj hw
  let U := withNumbers (P.limit s).T a r 0
  have m : WardLabels.Local U ω := ⟨{ L.rules with }, L.sep, L.single, L.rotate⟩
  exact ⟨WardLabels.mixed m w z ⟨(cs s e).J,(cs s e).Jb⟩ ⟨(sp s e).spin,(sp s e).spinb⟩ h.δbJ,
    fun i => var_der L (w i).1, fun i => var_der L (w i).2, der_der L⟩

theorem implement_at (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (words : SeparatedWords P E) (odd : Energy.OddCurrents P) (cons : CurrentConserved P)
    (ward : EuclideanWard P) (real : ChargeWitness.WardAtRealTime) (cs : CurrentStar P)
    (closed : ChargesFromLabels) (tc : TotalFromCharge) (sup : ∀ t, (∃ Q Qb, ChargeActionT (withQ (P.limit t).T Q Qb)) → ChargeActionT (P.limit t).T)
    (sp : ChargeSpin P) (s : Selection P.R) (e : EnergyZero (P.limit s).T)
    {a : ℝ} {r : ℂ} (mx : ChargeSquare.MixedAt (withNumbers (P.limit s).T a r 0)) :
    ChargeActionT (P.limit s).T := by
  have sv := starVariation l c ch words odd cons ward real cs
  have B := built l c ch s
  have ss (V) : (P.limit s).T.star ((P.limit s).T.star V) = V := by
    obtain ⟨V,rfl⟩ := B.onto V
    rw [B.star,B.star]
    exact (null_iff B _ _).1 ((l.refl s).star_star V)
  have ps := par_star_of_built (l.rot s) B
  have t (α) := totalAtRealTime tc l c ch words odd cons ward real cs s e α
  let U := withNumbers (P.limit s).T a r 0
  have same (D : Module.End ℂ (P.limit s).T.L) (p w : Word (P.limit s).T.L) :
      @varied U D (vev U) p w = @varied (P.limit s).T D (vev (P.limit s).T) p w := by
    induction w generalizing p with
    | nil => rfl
    | cons q w ih =>
      obtain ⟨V,g⟩ := q
      rw [varied,varied]
      exact congrArg (_ + ·) (ih _)
  obtain ⟨Q,Qb,k⟩ := closed U { B.fields with } { B.relativity with }
    (mixtureInjective_of_leaves l c ch s)
    (fun α V => ⟨par_δ (sp s e) α V, par_δb (sp s e) α V⟩) mx (sv s e)
    (fun α w hw => ⟨(same _ [] w).trans (t α w hw),
      (same _ [] w).trans (total_mirror B.fields ss ps (sv s e α) (t α) w hw)⟩)
  exact sup s ⟨Q,Qb,k.star,k.vacuum,k.variation⟩

end TraceSpin

#print axioms TraceSpin.at_witness
#print axioms TraceSpin.implement_at
