import ChargeLimit.Auxiliary

/-! The uncorrected fields of σ = λ + ξ. On disjoint sites, integrating
over ξ will produce the −6 in each bilinear, with no cross contractions.
This file records the support argument in the exterior algebra. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Finite

abbrev MatrixZ := Matrix Paper.Field Paper.Field ℂ
abbrev Sites (N : ℕ+) := List (Lattice N × Paper.Field)
variable {N : ℕ+}

def coefficient (u : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  chargeConj * ((1/2 : ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))

def bare (x : Lattice N) (U : GaugeField (N*2)) : Paper.Field → Grassmann N
  | .bilinear u => ∑ α, ∑ β, ∑ a,
      coefficient u α β • (gluino (x,α,a) * gluino (x,β,a))
  | .strength ρ σ α => latticeField x U (.strength ρ σ α)

def raw (Z : MatrixZ) (x : Lattice N) (U : GaugeField (N*2)) (l : Paper.Field) :
    Grassmann N := ∑ m, Z l m • bare x U m

def rawWord (Z : MatrixZ) (U : GaugeField (N*2)) (w : Sites N) : Grassmann N :=
  (w.map fun i => raw Z i.1 U i.2).prod

def literal (Z : MatrixZ) (U : GaugeField (N*2)) (w : Sites N) : Grassmann N :=
  (w.map fun i => mixed Z i.1 U i.2).prod

variable {x y : Lattice N} {Y : Double N}

lemma Apart.bare (h : Apart x Y) (hy : y ≠ x) (U : GaugeField (N*2)) (l : Paper.Field) :
    Apart x (Y * shiftedField N (bare y U l)) := by
  cases l with
  | bilinear u =>
    simp only [Finite.bare,map_sum,map_smul,map_mul,Finset.mul_sum,mul_smul_comm,← mul_assoc]
    exact apart_sum fun _ => apart_sum fun _ => apart_sum fun _ =>
      ((h.shifted hy).shifted hy).smul _
  | strength ρ σ α =>
    simp only [Finite.bare,latticeField,map_sum,map_smul,Finset.mul_sum,mul_smul_comm]
    exact apart_sum fun _ => (h.shifted hy).smul _

lemma Apart.raw (h : Apart x Y) (hy : y ≠ x) (Z : MatrixZ)
    (U : GaugeField (N*2)) (l : Paper.Field) :
    Apart x (Y * shiftedField N (raw Z y U l)) := by
  simp only [Finite.raw,map_sum,map_smul,Finset.mul_sum,mul_smul_comm]
  exact apart_sum fun _ => (h.bare hy U _).smul _

lemma raw_snoc (Z : MatrixZ) (U : GaugeField (N*2)) (w : Sites N) (j : Lattice N × Paper.Field) :
    rawWord Z U (w ++ [j]) = rawWord Z U w * raw Z j.1 U j.2 := by simp [rawWord]

lemma literal_snoc (Z : MatrixZ) (U : GaugeField (N*2)) (w : Sites N)
    (j : Lattice N × Paper.Field) :
    literal Z U (w ++ [j]) = literal Z U w * mixed Z j.1 U j.2 := by simp [literal]

theorem raw_apart (Z : MatrixZ) (U : GaugeField (N*2)) (w : Sites N)
    (hx : x ∉ w.map Prod.fst) : Apart x (shiftedField N (rawWord Z U w)) := by
  induction w using List.reverseRecOn with
  | nil => simpa [rawWord] using apart_one x
  | append_singleton w j ih =>
    rw [raw_snoc,map_mul]
    simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton,
      not_or] at hx
    exact (ih hx.1).raw (Ne.symm hx.2) Z U j.2

end ChargeLimit.Finite
