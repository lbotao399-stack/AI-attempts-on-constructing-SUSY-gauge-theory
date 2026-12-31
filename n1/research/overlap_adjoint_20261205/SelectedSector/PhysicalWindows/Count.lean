import PhysicalWindows.Flat

/-! Bound the number of distinct generated axial squares at fixed lift size, irrespective of the period, path multiplicities and number of choices. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851
  ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851 ActualNativeFlatPatchGap851
  ActualNativeAxialWitnessGenerator851 ActualNativeGeneratedFlatGap851
open Sprint19 ActualFullGramEnergy851
variable {n : ℕ} [NeZero n] {B Kf Kc Kt : ℕ} {I F : Type}
variable {active : Finset (Coordinate n)} {e : Link n}
    {P : Finset (CurlRead n)} {Q : Cochain n → ℝ}

variable {base : Site n} {R : Finset (Link n)}

theorem lifted.count (h : lifted base R B) : R.card ≤ (B+1)^4*4 := by
  let enc : R → (Fin 4 → Fin (B+1)) × Fin 4 :=
    fun x => (fun i => ⟨offsets base x.val.1 i,Nat.lt_succ_of_le ((h _ x.property).1 i)⟩,x.val.2)
  have inj : Function.Injective enc := by
    intro x y q
    have he : offsets base x.val.1 = offsets base y.val.1 :=
      funext fun i => congrArg (fun z : (Fin 4 → Fin (B+1)) × Fin 4 => (z.1 i).val) q
    have hx := endAxial base x.val.1
    rw [he, endAxial] at hx
    exact Subtype.ext (Prod.ext hx.symm (congrArg (fun z : (Fin 4 → Fin (B+1)) × Fin 4 => z.2) q))
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    using Fintype.card_le_of_injective enc inj

theorem reads_length (x : Site n) (j : Fin 4) (t : List (Fin 4)) :
    (curlReads x j t).length = t.length := by
  induction t generalizing x with
  | nil => rfl
  | cons i t ih => simp only [curlReads,List.length_cons,ih]

def faceCount (B : ℕ) := (B+1)^4*4*(4*B)

theorem lifted.faces (h : lifted base R B) :
    (axialPatchCurls base R).card ≤ faceCount B := by
  unfold axialPatchCurls
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul R _ (4*B) ?_).trans ?_)
  · intro f hf
    refine (List.toFinset_card_le _).trans ?_
    rw [reads_length]
    exact tailLength _ _ _ (h f hf).1
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ h.count

theorem Stencil.faces (h : Stencil active B Kf Kc Kt e P Q) : P.card ≤ faceCount B := by
  cases h with
  | inside base root p q hp hq ha hb ht hl => exact hl.faces
  | crossing site site' path path' w w' hw0 hw'0 hw hw' he he' root root' left right
      conn weight hweight0 hweight hc base p q hp hq ha hb hlen hlen' hclen htlen hl =>
    exact hl.faces

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.lifted.count
#print axioms XuGap.PhysicalWindows.reads_length
#print axioms XuGap.PhysicalWindows.faceCount
#print axioms XuGap.PhysicalWindows.lifted.faces
#print axioms XuGap.PhysicalWindows.Stencil.faces
