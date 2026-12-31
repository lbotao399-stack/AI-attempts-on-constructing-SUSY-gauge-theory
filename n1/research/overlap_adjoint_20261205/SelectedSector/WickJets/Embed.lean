import WickJets.Envelope

/-! Extend a chosen unit row at each actual occurrence to the physical alphabet. Missing keys contribute zero and the two ends of each pair use their own rows. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths GroupedPaths
variable {Ω X I Y : Type} {N n k : ℕ} {α s q h : ℝ}
variable [Fintype Y] [LinearOrder Y]
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : Fin n ↪ Fin N) (τ : PhysicalKeys.assignment A C k key)

def extend (x : balls n (row Y (Fin N))) :=
  Function.extend key x.val (fun _ => 0)

omit [LinearOrder Y] in
theorem extend_norm (x : balls n (row Y (Fin N))) (i : Fin N) (t : Option (Y ⊕ Fin N)) :
    ‖extend key x i t‖ ≤ 1 := by
  by_cases e : ∃ j, key j = i
  · obtain ⟨j,rfl⟩ := e
    rw [extend,key.injective.extend_apply]
    exact (norm_le_pi_norm _ _).trans (x.property j)
  · rw [extend,Function.extend_apply' _ _ _ e]
    simp

def vOpen (x : balls n (row Y (Fin N))) (i : Fin N) (y : Y) :=
  extend key x i (some (Sum.inl y))

def vPair (x : balls n (row Y (Fin N))) (i j : Fin N) :=
  extend key x i (some (Sum.inr j)) * extend key x j none

omit [LinearOrder Y] in
theorem vOpen_le (x : balls n (row Y (Fin N))) (i : Fin N) (y : Y) :
    ‖vOpen key x i y‖ ≤ 1 := extend_norm key x _ _

omit [LinearOrder Y] in
theorem vPair_le (x : balls n (row Y (Fin N))) (i j : Fin N) :
    ‖vPair key x i j‖ ≤ 1 := by
  rw [vPair,norm_mul]
  exact mul_le_one₀ (extend_norm key x _ _) (norm_nonneg _) (extend_norm key x _ _)

def tested (h : ℝ) (y : Finset Y) :=
  table key (PhysicalKeys.outgoing (mass A) (mass C) k key τ ())
    (PhysicalKeys.paired (mass A) (mass C) k key τ ()) h y

theorem test_eq (h : ℝ) (y : Finset Y) (x : balls n (row Y (Fin N))) :
    tested A C k key τ h y x.val =
      PhysicalKeys.reading (testPaths A _ (vOpen_le key)) (testPaths C _ (vPair_le (Y := Y) key))
        k key h τ x y := by
  have o : PhysicalKeys.outgoing (testPaths A _ (vOpen_le key))
      (testPaths C _ (vPair_le (Y := Y) key)) k key τ x =
      opened (PhysicalKeys.outgoing (mass A) (mass C) k key τ ()) x.val := by
    funext i z
    rw [PhysicalKeys.outgoing,test_open,opened,vOpen,extend,key.injective.extend_apply]
    rfl
  have c : PhysicalKeys.paired (testPaths A _ (vOpen_le key))
      (testPaths C _ (vPair_le (Y := Y) key)) k key τ x =
      paired key (PhysicalKeys.paired (mass A) (mass C) k key τ ()) x.val := by
    funext i j
    rw [PhysicalKeys.paired,test_pair,paired,vPair,extend,key.injective.extend_apply,
      key.injective.extend_apply]
    rfl
  rw [PhysicalKeys.reading,PhysicalKeys.table,o,c]
  rfl

end
end XuGap.WickJets
#print axioms XuGap.WickJets.extend
#print axioms XuGap.WickJets.extend_norm
#print axioms XuGap.WickJets.vOpen
#print axioms XuGap.WickJets.vPair
#print axioms XuGap.WickJets.vOpen_le
#print axioms XuGap.WickJets.vPair_le
#print axioms XuGap.WickJets.tested
#print axioms XuGap.WickJets.test_eq
