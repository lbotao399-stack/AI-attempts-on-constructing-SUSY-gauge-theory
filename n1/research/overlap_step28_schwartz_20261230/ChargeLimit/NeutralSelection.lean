import ChargeLimit.NeutralDensity

/-! Project at the integrand. The vacuum and the two opposite halves
are supported at zero index. Only the two like products can leave it. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Neutral
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta)
open Contact (C weighted)
open Finite (IndexWindow MatrixZ letters)
open Sector (Homogeneous charge Degree)
variable {N : ℕ+} {j : ℕ} {X Y : Grassmann N} {p q : Component N}
  {β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {u v : Bool}

open ScalarMass (term)
open Sector (index)

lemma select {s : ℤ} (hw : IndexWindow N κ) (hx : Homogeneous s X)
    (hi : index U ≠ s) : density β κ U (undo N X) = 0 := by
  by_contra h
  obtain ⟨hr,_,_⟩ := hw β U (supports h).1
  apply hi
  apply hx.support _ _ hr
  rw [← Contact.wick_one]
  exact (supports h).2

lemma single (hw : IndexWindow N κ) (β : ℝ) (u : Bool) (U : GaugeField (N*2)) :
    density β κ U (undo N (half N u)) = 0 := by
  by_cases h : wilsonWeight β κ U = 0
  · simp [density,weighted,h]
  obtain ⟨_,j,hj⟩ := hw β U h
  refine select hw (charged N u) ?_
  have he : index U = ↑(4*j) := by rw [index,hj]; push_cast; rfl
  rw [he]
  have hm : 4*j ≠ charge (.bilinear u) := by cases u <;> simp [charge] <;> omega
  exact_mod_cast hm

lemma neutral (N : ℕ+) : Homogeneous 0 (half N true * half N false) := by
  simpa [charge] using (charged N true).mul (charged N false)

lemma off (hw : IndexWindow N κ) (hi : index U ≠ 0) :
    density β κ U (undo N (half N true * half N false)) = 0 :=
  select hw (neutral N) (by simpa using hi)

lemma like (hw : IndexWindow N κ) (hi : index U = 0) (u : Bool) :
    density β κ U (undo N (half N u * half N u)) = 0 := by
  refine select hw ((charged N u).mul (charged N u)) ?_
  rw [hi]
  cases u <;> norm_num [charge]

end ChargeLimit.Neutral
