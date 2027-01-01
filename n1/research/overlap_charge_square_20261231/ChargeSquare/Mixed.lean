import ChargeSquare.Vanishing
import LatticeDag.Split.Charges.Halves

/-! Extract the mixed relation before constructing the full supersymmetry algebra. -/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag

namespace ChargeSquare

open LatticeGap.Xi LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Action LatticeDag.NameList
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {E : Euclid P}

def MixedAt (T : Theory) : Prop :=
  ∀ α β V, T.δ α (T.δb β V) + T.δb β (T.δ α V) = (T.a : ℂ) • T.dd α β V

theorem current_spin (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (mir : Action.MirrorNames P) (spin : CurrentSpinHalf P) : CurrentSpin P := by
  intro s e
  refine currentSpin_mirror (mir s e) ?_ (spin s e)
  intro A B V
  have b := built l c ch s
  obtain ⟨V,rfl⟩ := b.onto V
  rw [b.rot, b.star, b.star, b.rot]
  exact (null_iff b _ _).1 ((l.rot s).star_rot (conjM B) (conjM A) A B
    (by ext; simp [conjM]) (by ext; simp [conjM]) V)

theorem translations (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) (ward : EuclideanWard P) (stress : StressWard P)
    (cs : CurrentSpin P) (sp : ChargeSpin P) (cv : CurrentVariations P)
    (s : Selection P.R) (e0 : EnergyZero (P.limit s).T) :
    MixedAt (P.limit s).T ∧
    ∀ μ V, (P.limit s).T.δ 0 ((P.limit s).T.der μ V) =
      (P.limit s).T.der μ ((P.limit s).T.δ 0 V) := by
  obtain ⟨q,e,ω,hq,he,hω,L⟩ := exists_local l c chosen words s
  have onto := (built l c chosen s).onto
  have w := ward s onto e0 q e ω hq he hω
  exact ⟨mixed L w (stress s onto e0 q e ω hq he hω) (cs s e0) (sp s e0) (cv s e0).δbJ,
    var_der L (w 0).1⟩

end ChargeSquare

#print axioms ChargeSquare.current_spin
#print axioms ChargeSquare.translations
