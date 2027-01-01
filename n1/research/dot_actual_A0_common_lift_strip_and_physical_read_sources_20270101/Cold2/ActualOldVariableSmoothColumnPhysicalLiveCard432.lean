import ActualOldVariableSmoothColumnResidueDigits432
import ActualOrderedLiftRouteCore432

/-! Actual Paper old centered smooth column physical live labels.
An injection into the solved residue digits × the original 24
path orders gives the fine-row cardinal without quotienting
periodic winding labels. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {N M : ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩

/-- True literal Paper route endpoint coordinate. -/
theorem actualOldPaperRouteNet432 (x : Paper.Lattice N)
    (p : List Step) (i : Fin 4) :
    actualOccupiedPaperRouteEnd x p i =
      x i + (signedNet p i : ZMod N.val) := by
  induction p generalizing x with
  | nil => simp [actualOccupiedPaperRouteEnd,signedNet]
  | cons s p ih =>
    rw [actualOccupiedPaperRouteEnd,ih]
    cases s with
    | inl j =>
      by_cases h:j=i <;>
        simp [actualOccupiedPaperEnd,Paper.unitStep,signedNet,h,List.count_cons] <;>
        push_cast <;> ring
    | inr j =>
      by_cases h:j=i <;>
        simp [actualOccupiedPaperEnd,Paper.unitStep,signedNet,h,List.count_cons] <;>
        push_cast <;> ring

theorem actualOldVariableColumnRouteEnd432 (L m : ℕ)
    (x : Paper.Lattice N) (p : ActualFirstVariablePathChoice L m)
    (i : Fin 4) :
    actualOccupiedPaperRouteEnd x (actualFirstVariableRoute L m p) i =
      x i + (actualFirstVariableOffset L m p.1 i : ZMod N.val) := by
  rw [actualOldPaperRouteNet432]
  change x i + (signedNet
    (actualOrderedLiftRoute p.2 (actualFirstVariableOffset L m p.1)) i : ZMod N.val)=_
  rw [actualOrderedLiftNet]

variable (L m : ℕ) [NeZero L]
variable (hn : N.val = L*M.val)
local notation "ρ" => ZMod.castHom (show L ∣ N.val by exact ⟨M.val,hn⟩) (ZMod L)

/-- The direct smooth root map in actual centered Paper chart;
not an unshifted native point. -/
theorem actualOldSmoothRootInjective432 :
    Function.Injective (actualSmoothRoot (N:=N) (M:=M) L) := by
  intro x y h
  funext i
  have hL : 0<L := NeZero.pos L
  have hc : (L-1)/2<L := by omega
  have hx : L*(x i).val+(L-1)/2<N.val := by
    rw [hn]
    have ht := (x i).val_lt
    nlinarith
  have hy : L*(y i).val+(L-1)/2<N.val := by
    rw [hn]
    have ht := (y i).val_lt
    nlinarith
  have he := congrArg (fun z : Paper.Lattice N => (z i).val) h
  simp only [actualSmoothRoot,ZMod.val_natCast,Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy] at he
  apply ZMod.val_injective
  have hxy : L*(x i).val=L*(y i).val := by omega
  exact Nat.eq_of_mul_eq_mul_left hL hxy

/-- The actual fine residue relative to the true standard
centered root L*y+(L−1)/2; original cuts are carried by the
already chosen centered physical chart. -/
def actualOldVariableColumnResidual432 (x : Paper.Lattice N) : Fin 4 → ZMod L :=
  fun i=>ρ (x i)-(((L-1)/2 : ℕ) : ZMod L)

abbrev ActualOldVariablePhysicalLivePath432 (x : Paper.Lattice N) :=
  {p : Paper.Lattice M × ActualFirstVariablePathChoice L (m+1) //
    actualOccupiedPaperRouteEnd x (actualFirstVariableRoute L (m+1) p.2)=
      actualSmoothRoot L p.1}

theorem actualOldVariablePhysicalLiveResidue432
    (x : Paper.Lattice N) (p : ActualOldVariablePhysicalLivePath432 L m x) :
    ∀ i : Fin 4, actualOldVariableColumnResidual432 L hn x i +
      (actualFirstVariableOffset L (m+1) p.val.2.1 i : ZMod L)=0 := by
  intro i
  have he := congrArg (fun z : Paper.Lattice N => ρ (z i)) p.property
  rw [actualOldVariableColumnRouteEnd432] at he
  simp [actualSmoothRoot,map_add,map_natCast,map_intCast,ZMod.natCast_self] at he
  unfold actualOldVariableColumnResidual432
  linear_combination he

/-- Keep the full digit tuple and order. Distinct physical
coarse targets cannot collapse, since the same true endpoint
is the actual centered root and that root map is injective. -/
def actualOldVariablePhysicalLiveToResidue432
    (x : Paper.Lattice N) (p : ActualOldVariablePhysicalLivePath432 L m x) :
    ActualVariableLiveResidueDigits432 L m
      (actualOldVariableColumnResidual432 L hn x) × Equiv.Perm (Fin 4) :=
  (⟨p.val.2.1,actualOldVariablePhysicalLiveResidue432 L m hn x p⟩,p.val.2.2)

theorem actualOldVariablePhysicalLiveToResidue_inj432 (x : Paper.Lattice N) :
    Function.Injective (actualOldVariablePhysicalLiveToResidue432 L m hn x) := by
  intro p q he
  have hd := congrArg (fun z => z.1.val) he
  have ho := congrArg Prod.snd he
  have hp : p.val.2=q.val.2 := Prod.ext hd ho
  have hy : p.val.1=q.val.1 := by
    apply actualOldSmoothRootInjective432 L hn
    rw [←p.property,←q.property,hp]
  apply Subtype.ext
  exact Prod.ext hy hp

theorem actualOldVariablePhysicalLivePathCard432 (x : Paper.Lattice N) :
    Fintype.card (ActualOldVariablePhysicalLivePath432 (M:=M) L m x)
      ≤ L^(4*m)*24 := by
  classical
  have h := Fintype.card_le_of_injective _
    (actualOldVariablePhysicalLiveToResidue_inj432 (M:=M) L m hn x)
  exact h.trans_eq (actualVariableLiveResiduePathCard432 L m
    (actualOldVariableColumnResidual432 L hn x))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldVariablePhysicalLivePathCard432
