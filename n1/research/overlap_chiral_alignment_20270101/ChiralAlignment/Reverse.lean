import ChiralAlignment.Forward
import ChiralAlignment.Kernel
import AxialCurrent.Recovery

/-! The converse at the existing physical interface. Force nontrivial action from a free vector of doubled level six. The charged high reading rules out stationary motion of both names. -/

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
open LatticeDag.Construct LatticeOpen
namespace ChiralAlignment

variable {P : Programme} {E : Euclid P} {n : Names}

theorem nontrivial_action {T : Theory} {F : Frame freeM T} (f : F.Free3) :
    ∃ V : T.dim 6, T.δb 1 V ≠ 0 := by
  obtain ⟨i,h⟩ := (bounded f 1 pick ‖y‖ (show (0:ℝ) < 1 by norm_num)).exists
  refine ⟨(F.J 6 i).symm y,fun z => ?_⟩
  have t := h _ z (by rw [LinearEquiv.apply_symm_apply])
  rw [LinearEquiv.apply_symm_apply] at t
  change ‖detect y‖ < 1 at t
  simp [right_exact] at t

theorem readings_of_two (l : LatticeFacts P E) (ch : Chosen P E) (named : Named P n)
    (li : ListConditions n) (mir : MirrorNames P)
    (sup : ∀ t, (∃ Q Qb, ChargeActionT (withQ (P.limit t).T Q Qb)) → ChargeActionT (P.limit t).T)
    (w : FixedWords.Readings P E) (rot : LatticeRotations E) (curr : QuarterCurrent n)
    (stress : StressWard P) (fr : ShortDistanceFrame freeM P)
    (pair : ChargedWave.Pair P n)
    (half : TwoMultiplet P) : Input P n := by
  have c := Recon.closedLeaves
  have rotations := ChargeSquare.rotation_part fr
  have dim (s) (e) := (half s e).1
  have spin := ChargeSquare.spin_from_rotations rot (built l c ch) named curr dim rotations
  have cs := ChargeSquare.current_spin l c ch mir spin
  have sp := chargeSpin_of_ward l c ch w.words w.ward cs
  have cons := currentConserved_of_ward l c ch w.words w.ward stress
  intro s e
  have B := built l c ch s
  obtain ⟨low,a,h⟩ := half s e
  obtain ⟨F,f,-,-⟩ := fr s e B.rotations
  obtain ⟨ca,al,-⟩ := early l ch named li.dims mir sup w rot curr stress rotations dim s e
    (a := a) h.δbJ
  have sc := MassScalar.phi_scalar rot s B named li.name li.dims.φ f
  have refl := reflected_scalar l c ch mir s e sc
  have ss (V) : (P.limit s).T.star ((P.limit s).T.star V) = V := by
    obtain ⟨V,rfl⟩ := B.onto V
    rw [B.star,B.star]
    exact (null_iff B _ _).1 ((l.refl s).star_star V)
  have sv := starVariation l c ch w.words w.odd cons w.ward WardReal.wardAtRealTime (currentStar_of_mirror mir) s e
  have x : (P.limit s).T.par (P.limit s).T.φ = (P.limit s).T.φ := sc _
  have y : (P.limit s).T.par (P.limit s).T.φb = (P.limit s).T.φb := refl _
  let T := (P.limit s).T
  let U := withNumbers T a 0 0
  have su : ChargeSpinT U := ⟨(sp s e).spin,(sp s e).spinb⟩
  have m : MirrorT U := ⟨(mir s e).φ,(mir s e).R,(mir s e).J,(mir s e).Θ⟩
  obtain ⟨V,hv⟩ := nontrivial_action f
  have pos := scale_pos (T := U) { B.fields with } { B.relativity with }
    (mixtureInjective_of_leaves l c ch s) su ca al ⟨1,V.val,Or.inr hv⟩
  have live : T.δb 1 T.φb ≠ 0 := physical_active (T := U) al pos m h.chiral ss sv x y
    (lamb_spin su refl) (plane_moves l c ch w.words named pair s e x y)
  obtain ⟨ω,D⟩ := device l ch named w.words w.ward s e
  exact ⟨low,calibrate (fixed_reading D (h.chiral 1) live),a,h.δbJ⟩

theorem iff_two (l : LatticeFacts P E) (ch : Chosen P E) (named : Named P n)
    (li : ListConditions n) (mir : MirrorNames P)
    (sup : ∀ t, (∃ Q Qb, ChargeActionT (withQ (P.limit t).T Q Qb)) → ChargeActionT (P.limit t).T)
    (w : FixedWords.Readings P E) (rot : LatticeRotations E) (curr : QuarterCurrent n)
    (stress : StressWard P) (fr : ShortDistanceFrame freeM P)
    (pair : ChargedWave.Pair P n) :
    Input P n ↔ TwoMultiplet P :=
  ⟨supply l ch named li mir w rot curr (ChargeSquare.rotation_part fr),
    readings_of_two l ch named li mir sup w rot curr stress fr pair⟩

end ChiralAlignment

#print axioms ChiralAlignment.nontrivial_action
#print axioms ChiralAlignment.readings_of_two
#print axioms ChiralAlignment.iff_two
