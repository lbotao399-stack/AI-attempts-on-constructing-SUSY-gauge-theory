import ChargeLimit.SectorDegree
import ChargeLimit.SectorLetters

/-! A functional which detects a filtered polynomial detects some
homogeneous polynomial with absolute charge at most the degree. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {n m : ℕ} {A B : Grassmann N}

lemma homogeneous_gen (p : Component N) : Homogeneous (chirality p) (gluino p) :=
  fun t => spin t p

lemma charge_step {q : ℤ} (h : |q| ≤ (n:ℤ)) (p : Component N) :
    |q + chirality p| ≤ (↑(n+1):ℤ) := by
  have e : |chirality p| = 1 := by rw [chirality]; split <;> norm_num
  rw [Nat.cast_add,Nat.cast_one]
  exact (abs_add_le _ _).trans (add_le_add h e.le)

theorem Degree.detect {E : Type} [AddCommGroup E] [Module ℂ E]
    (ha : Degree n A) (F : Grassmann N →ₗ[ℂ] E) (h : F A ≠ 0) :
    ∃ (q : ℤ) (Y : Grassmann N), |q| ≤ (n:ℤ) ∧ Homogeneous q Y ∧ F Y ≠ 0 := by
  induction ha generalizing F with
  | one => exact ⟨0,1,by simp,Homogeneous.one _,h⟩
  | @add n A B _ _ i j =>
    by_cases hA : F A = 0
    · rw [map_add,hA,zero_add] at h
      exact j F h
    exact i F hA
  | smul z _ i =>
    rw [map_smul] at h
    exact i F (fun he => h (by rw [he,smul_zero]))
  | append p _ i =>
    obtain ⟨q,Y,hq,hY,hF⟩ := i (F.comp (LinearMap.mulRight ℂ (gluino p))) h
    exact ⟨_,_,charge_step hq p,hY.mul (homogeneous_gen p),hF⟩

theorem Degree.index_bound (ha : Degree n A) (cut : Lattice N) (V : GaugeField N)
    (hr : Paper.Regular V) (h : reading cut V A ≠ 0) :
    ∃ q : ℤ, latticeIndex cut V = q ∧ |q| ≤ (n:ℤ) := by
  let F := (berezin.comp (LinearMap.mulLeft ℂ (gaussian (C N * overlap cut V)))).comp (average N)
  have he : average N (wick N (-1) A) = A := by rw [← wick_one,wick_right]
  have hF : F (wick N (-1) A) ≠ 0 := by
    change reading cut V (average N _) ≠ 0
    rwa [he]
  obtain ⟨q,Y,hq,hY,hy⟩ := (ha.contracted (-1)).detect F hF
  exact ⟨q,hY.support cut V hr hy,hq⟩

end ChargeLimit.Sector
