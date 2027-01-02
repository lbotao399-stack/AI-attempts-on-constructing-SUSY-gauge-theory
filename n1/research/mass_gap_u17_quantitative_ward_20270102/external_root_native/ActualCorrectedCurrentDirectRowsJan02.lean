import ActualCorrectedShortAffineTouchingRowsJan02
import B7ActualOldAnalyticPairedRawEnergy432

/-! Exact physical grouped affine row roster, before numerical
color resolution, for the current corrected short evaluator.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSixPhysicalRows851
  XuGap.ActualEnergyOccurrence851 XuGap.ActualOwnerNativeAnchorAffineBind851
variable {N M : ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
local notation "RR" => ActualOldAllChannelInputRow432 N M

def actualCorrectedRawShortDirectRowsJan02
    (selected : H → InputRow F B → Bool) (h : H)
    (p : RawRow F B C K) : Finset RR :=
  match p with
  | .inl f =>
    ((Finset.univ : Finset (Fin 2 × Fin 3)).image
      (fun ic => (h,.inl (f,ic.1,ic.2)) : RR)).filter
      (fun a => selected a.1 a.2 = true)
  | .inr (.inl b) =>
    ((Finset.univ : Finset (Fin 3)).image
      (fun c => (h,.inr (b,c)) : RR)).filter
      (fun a => selected a.1 a.2 = true)
  | .inr (.inr _) => ∅

/-- Keep the same physical face and Fin2 or physical bond,
erase only the selected color. All three actual labels remain
distinct. Original physicalAffineSelected ignores color;
its actual selected roster and same H200 anchor hence include
the entire block whenever its original row is selected. -/
def actualCorrectedMeanShortDirectRowsJan02
    (h : H) (p : InputRow F B) : Finset RR :=
  match p with
  | .inl (f,i,_) =>
    (Finset.univ : Finset (Fin 3)).image (fun c => (h,.inl (f,i,c)) : RR)
  | .inr (b,_) =>
    (Finset.univ : Finset (Fin 3)).image (fun c => (h,.inr (b,c)) : RR)

end Step17Source.Occupied.Marked
