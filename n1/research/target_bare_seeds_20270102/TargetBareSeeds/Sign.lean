import TargetBareSeeds.Slots

/-! A negative step changes the sign on the test. Neither the auxiliary vacuum nor another fitted normalization enters. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
open TargetBareTransport
open TargetBareDifferences (D code family family_path family_reference Seeds)
open TargetBareClover (mixtures reference)
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
  {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {F : Seeds}
open TargetBareDifferences (Axis Path)
variable {m : ℕ} {u w : Word Y.R} {f : Test}
theorem same_field (h : IsBare Y (family p N F) κ)
    (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (m n : ℕ) {r s : Bare}
    (eq : family p N F m n r = family p N F m n s) (u w : Word Y.R) (f : Test) :
    Y.value c β m n (u ++ (κ r,f) :: w) = Y.value c β m n (u ++ (κ s,f) :: w) := by
  simp only [RawArray.value,List.map_append,List.map_cons,Y.parity,h.field,eq]

theorem neg_row (hc : IsCutoff c) (hp : ∀ i, 0 < p i) (β : ℕ → ℕ → ℝ)
    (n : ℕ) {r : Y.R} (sep : Separate (p m) (u ++ (r,f) :: w)) :
    Y.value c β m n (u ++ (-r,f) :: w) = Y.value c β m n (u ++ (r,-f) :: w) := by
  obtain ⟨L,H⟩ := row_linear hc β n sep
  rw [neg_test hc hp, H, H, map_neg]

theorem signed_code (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (F : Seeds)
    (m n : ℕ) (a : Axis) (s : Path) (v : Bare) :
    family p N F m n (code (a :: s) v) =
      family p N F m n (if a.2 then -D a.1 (code s v) else D a.1 (code s v)) := by
  have e (i : Fin 4) :
      family p N F m n (D i (code s v)) =
        TargetBareDifferences.centred (N m n / (2 * p m) : ℝ) (Pi.single i 1)
          (family p N F m n (code s v)) :=
    TargetBareDifferences.fixed_derivative TargetBareDifferences.depth i _ _ _
  rw [family_path,TargetBareDifferences.jets]
  rcases a with ⟨i,b⟩
  cases b
  · exact (congrArg _ (family_path p N F m n s v).symm).trans (e i).symm
  · have nd : TargetBareDifferences.disp (i,true) = -(Pi.single i 1 : Point) := by
      funext l
      simp [TargetBareDifferences.disp,Pi.single_apply]
      split <;> simp
    simp only [if_true,nd,TargetBareDifferences.negative,LinearMap.comp_apply,LinearMap.neg_apply,
      map_neg,e,family_path]

theorem lower_signed (h : IsBare Y (family p N F) κ)
    (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    {s : Path} {v : Bare} (b : positionBound Y c β m u w (κ (code s v)))
    (sep : Separate (p m) (u ++ (κ (code s v),f) :: w)) (a : Axis) :
    close (fun n => Y.value c β m n (u ++ (κ (code (a :: s) v),f) :: w))
      (fun n => Y.value c β m n (u ++ (κ (code s v),step a f) :: w)) := by
  apply (close.eq (fun n => same_field h c β m n (signed_code p N F m n a s v) u w f)).trans
  unfold step
  split
  · rename_i ha
    have hb : positionBound Y c β m u w (κ (-code s v)) := by
      intro t ht
      simp only [map_neg]
      have hs := TargetBareTransport.insert ht (κ (code s v))
      simp_rw [neg_row hc hp β _ hs]
      exact b _ (shrink hs (tsupport_neg _).subset)
    rw [← map_neg]
    apply (value_lower h hc hp hN hb (TargetBareTransport.insert sep _) a.1).trans
    apply close.eq
    intro n
    rw [map_neg, neg_row hc hp β n (shrink sep (lower_sub a.1 f))]
  · exact value_lower h hc hp hN b sep a.1

end
end TargetBareSeeds

#print axioms TargetBareSeeds.same_field
#print axioms TargetBareSeeds.neg_row
#print axioms TargetBareSeeds.signed_code
#print axioms TargetBareSeeds.lower_signed
