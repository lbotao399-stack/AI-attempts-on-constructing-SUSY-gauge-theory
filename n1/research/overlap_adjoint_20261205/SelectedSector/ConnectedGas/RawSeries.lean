import ConnectedGas.Intrinsic

/-! An exact sum over every ordered assignment including the vacuum gives the physical exterior series on the original signed inherited space. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths PhysicalKeys GroupedPaths
open OriginalActualThreeListArgumentMatrices948 OriginalOffcapInheritedThreeListPair948
variable {Ω f g J I : Type} [Fintype f] [Fintype g] [Fintype J] [DecidableEq f]
    [LinearOrder (SignedSlot g)] {n : I → ℕ} {N : ℕ} {α s q h W B η : ℝ}
    {V : Transfer Ω f g J} {D : Ω → Matrix (f ⊕ g) J ℂ}
    {Pplus J₀ Pminus P : Ω → Matrix f f ℂ}
    (L : physicalLayers α (s/W^3) q V D Pplus J₀ Pminus P)
    (e : Fin N ≃ ActualSlots f) (key : ∀ i, Fin (n i) ↪ SignedSlot f)

variable [Fintype I]
    (k : ℕ) (a : Ω → I → ℂ)
    (ha : 0 ≤ α) (pr : 0 < W) (cap : W^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (cl : W^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1)
    (p : L.paired.cap (B*W^2))
    (x : Ω) (y : Finset (SignedSlot g))
    (pay : ∀ v : Finset I, ∑ i ∈ v, ‖weighted (d := n) h a x i‖ *
      (widthCost s q 1 B/W^3)^(n i) ≤ η)

include ha pr cap hs hb cl p pay in
theorem restored_exp :
    let Ao := restrictOpen L.opened e.toEmbedding
    let Cp := restrictPair L.paired e.toEmbedding
    let f := fun t : series (PhysicalKeys.roster Ao Cp k (inputKeys e key) (s/W^3) q h) =>
      ordered Ao Cp k (inputKeys e key) (weighted (d := n) h a) t.2 x y
    HasSum (fun m : ℕ => (h:ℂ)^y.card *
      intrinsic V D Pplus J₀ Pminus P x y (seriesTerm (inputLists key) (a x) m)) (∑' t, f t) := by
  intro Ao Cp f
  have oa : Ao.cap (s/W^3) := fun i => L.op (e i)
  have cp : Cp.cap (B*W^2) := restrict_cap L.paired e.toEmbedding p
  have sq : squareRows Cp.price q := restrict_square L.paired e.toEmbedding L.sq
  have eq := exponential_read Ao Cp k (inputKeys e key) ha pr cap hs hb cl oa cp sq
    a x y (code e) (inputLists key) (code_order e key) (inherited_skew L e x) pay
  exact eq.congr_fun fun m => congrArg ((h:ℂ)^y.card * ·) (original_order L e key (a x) x y m).symm

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.restored_exp
