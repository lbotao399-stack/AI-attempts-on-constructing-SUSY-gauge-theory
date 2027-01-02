import PhysicalComparison.Origin

/-! Count actual lifted occurrences directly. The quotient label and output direction suffice given the physical input plaquette, even when the same plaquette appears more than once in one box. -/
namespace XuGap.PhysicalComparison
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualNativeFaceSelectorBall851 (torusShift)
open ActualStoredFaceSelectorPrice851 (anchor anchorInjective)
open ActualRepairCompatiblePair851 (fineCenter)
open AxialSupply (Box lift site curvature)
open Step17Source.Occupied.Marked (ActualOldRawPatchFace432)
open PatchGap (Plaquette)
open scoped Classical
variable {l m : ℕ} [NeZero l] [NeZero m] {P W : ℕ} (R : ℕ)
    (hl : 0 < l) (h : P ≤ W*l)
local notation "root" => fineCenter l hl (n:=l*m) rfl
local notation "Faces" => ActualOldRawPatchFace432 (lift R (p:=P))

def label (h : P ≤ W*l) (x : Plaquette m × Faces) :
    (Box W × Direction) × Plaquette (l*m) :=
  ((copy h x.2.val.1,x.1.2), physical R (root x.1.1) x.2)

theorem label_inj : Function.Injective (label (m:=m) R hl h) := by
  rintro ⟨q,x⟩ ⟨p,y⟩ e
  have a : copy h x.val.1 = copy h y.val.1 := congrArg (fun z => z.1.1) e
  have b : q.2 = p.2 := congrArg (fun z => z.1.2) e
  have c : site R (root q.1) x.val.1 = site R (root p.1) y.val.1 :=
    congrArg (fun z => z.2.1) e
  have d : x.val.2 = y.val.2 := congrArg (fun z => z.2.2.val) e
  obtain ⟨u,v⟩ := recover_pair R hl h a c
  exact Prod.ext (Prod.ext u b) (Subtype.ext (Prod.ext v d))

def loadAt (v : Plaquette (l*m) → ℝ) (q : Plaquette m) (P : ℕ) :=
  ∑ f : ActualOldRawPatchFace432 (lift R (p:=P)), v (physical R (root q.1) f)

include h in
theorem overlap (v : Plaquette (l*m) → ℝ) (hv : ∀ p, 0 ≤ v p) :
    ∑ q, loadAt R hl v q P ≤ ((W:ℝ)^4*6) * ∑ p, v p := by
  have e := JointBox.inject _ (label_inj (m:=m) R hl h) (fun z => v z.2) (fun z => hv _)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (α₁:=Box W × Direction)] at e
  simpa only [loadAt,label,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.card_prod,Box,Fintype.card_fun,Fintype.card_fin,six,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat] using e

end
end XuGap.PhysicalComparison
#print axioms XuGap.PhysicalComparison.label
#print axioms XuGap.PhysicalComparison.label_inj
#print axioms XuGap.PhysicalComparison.loadAt
#print axioms XuGap.PhysicalComparison.overlap
