import ChargeLimit.NeutralChiral

/-! The site charge conjugation pairs only equal chiralities. This
will remove every cross contraction between the opposite halves. -/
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

lemma same (h : C N p q ≠ 0) : chirality p = chirality q := by
  obtain ⟨x,i,a⟩ := p
  obtain ⟨y,l,b⟩ := q
  fin_cases i <;> fin_cases l <;> simp [C,onSpin,chargeConj,chirality] at h ⊢

lemma signs (x : Lattice N) (i l : Fin 4) (a : Fin 3)
    (h : Finite.coefficient u i l ≠ 0) :
    2*chirality (x,i,a) = charge (.bilinear u) ∧
    2*chirality (x,l,a) = charge (.bilinear u) := by
  have hs := Sector.spin_sum u x i l a h
  unfold chirality at *
  cases u <;> simp only [charge,Bool.false_eq_true,↓reduceIte] at * <;>
    split_ifs at * <;> omega

lemma exclude (hu : v ≠ u) (hp : 2*chirality p = charge (.bilinear u))
    (hq : 2*chirality q = charge (.bilinear v)) : C N p q = 0 := by
  by_contra he
  rw [same he,hq] at hp
  cases v <;> cases u <;> simp_all [charge]

lemma pair_delta (p q r : Component N) (hp : C N p r = 0) (hq : C N q r = 0) :
    delta r (gluino p * gluino q) = 0 := by
  rw [Center.delta_gen,Center.delta_single,hp,hq,zero_smul,zero_smul,zero_mul,sub_zero]

end ChargeLimit.Neutral
