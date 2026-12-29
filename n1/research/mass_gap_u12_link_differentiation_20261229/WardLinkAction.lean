import XuGap.WardExternal
import XuGap.WardSpinAction

/-!
# The actual matrix correction in the ordered contact and the shuffle
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured.External

variable {n : ℕ} [NeZero n] {I : Type} (s : External n I) (R : LinkRotation n)
    (m : ℝ) (U : Config n)

def drift (i : I) : Test (Slot n) := s.f U i ᵥ* massTangent R m U

def contact : I → I → ℂ :=
  (physicalFrame n).gaugePair (s.f U) (s.v U) (s.df R U) (s.drift R m U) (s.db R U)

def changed : I → Acting (Slot n) :=
  (physicalFrame n).entry (s.df R U) (fun i => s.dv R U i + s.drift R m U i)

def inserted (l : List I) (a : Bra (Slot n)) : Bra (Slot n) :=
  shuffle (s.rows U) (variation (s.changed R m U) (s.contact R m U) a) l

theorem contact_entry (i j : I) :
    s.contact R m U i j =
      chargePair charge (s.df R U i) (s.v U j) -
      chargePair charge (s.df R U j) (s.v U i) +
      s.db R U i j - chargePair charge (s.drift R m U i) (s.f U j) := rfl

theorem contact_skew (hs : s.Smooth R) {β : ℝ} (ha : gaugeDensity β U ≠ 0) (i j : I) :
    s.contact R m U i j = -s.contact R m U j i := by
  have hu : WilsonOpen U := (link_slack ha).trans_lt (by norm_num)
  exact spin_pair_skew (centered_skew R β m U ha) (s.f U) (s.v U)
    (s.df R U) (s.db R U) (s.skew_birth hs U hu) i j

theorem spin_word {β : ℝ} (ha : gaugeDensity β U ≠ 0) (l : List I)
    (a da : Bra (Slot n)) :
    s.tangent R U l a da + centeredSpin R m U (s.rows U l a) =
      s.rows U l (da + centeredSpin R m U a) + s.inserted R m U l a :=
  spin_inside (centered_skew R β m U ha) (s.f U) (s.v U) (s.b U)
    (s.df R U) (s.dv R U) (s.db R U) l a da

#print axioms XuGap.Measured.External.drift
#print axioms XuGap.Measured.External.contact
#print axioms XuGap.Measured.External.changed
#print axioms XuGap.Measured.External.inserted
#print axioms XuGap.Measured.External.contact_entry
#print axioms XuGap.Measured.External.contact_skew
#print axioms XuGap.Measured.External.spin_word

end XuGap.Measured.External
