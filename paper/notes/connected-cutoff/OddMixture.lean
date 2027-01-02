import JointSource
import AxialSelection

/-! # Vanishing of ordered bilinear products after mixing

Absorb each surviving letter in the left factor. All positions, including
repeated sites, stay in their original order throughout the induction.
-/
namespace Paper.Occupied
open ConnectedCutoff

variable {N : ℕ+}

set_option maxRecDepth 6000 in
private theorem bilinear_mixture_zero (V : GaugeField (N*2)) (Z : Matrix Field Field ℂ)
    (hZ : ∀ b i j a, Z (.bilinear b) (.strength i j a) = 0)
    (s : List (Lattice N × Bool)) (M : Grassmann N)
    (h : ∀ v : List (Lattice N × Bool), v.map Prod.fst = s.map Prod.fst →
      berezin (M * (v.map fun p => latticeField p.1 V (.bilinear p.2)).prod) = 0) :
    berezin (M * (s.map fun p =>
      ∑ a, Z (.bilinear p.2) a • latticeField p.1 V a).prod) = 0 := by
  induction s generalizing M with
  | nil => simpa only [List.map_nil,List.prod_nil] using h [] rfl
  | cons p s ih =>
    rw [List.map_cons,List.prod_cons,Finset.sum_mul,Finset.mul_sum,map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    cases a with
    | strength i j a => rw [hZ,zero_smul,zero_mul,mul_zero,map_zero]
    | bilinear b =>
      rw [smul_mul_assoc,mul_smul_comm,← mul_assoc,map_smul]
      suffices he : berezin (M * latticeField p.1 V (.bilinear b) *
          (s.map fun q => ∑ a, Z (.bilinear q.2) a • latticeField q.1 V a).prod) = 0 by
        rw [he,smul_zero]
      apply ih
      intro v hv
      rw [mul_assoc]
      simpa only [List.map_cons,List.prod_cons] using
        h ((p.1,b) :: v) (by simp only [List.map_cons,hv])

theorem odd_bilinear_column {r : ℕ} (cut : Lattice N) (U : GaugeField N)
    (V : GaugeField (N*2)) (x : Fin r → Lattice N) (u : Fin r → Bool)
    (Z : Matrix Field Field ℂ)
    (hZ : ∀ b i j a, Z (.bilinear b) (.strength i j a) = 0)
    (h : ∀ v : List (Lattice N × Bool), v.map Prod.fst = List.ofFn x →
      berezin (gaussian (onSpin chargeConj * overlap cut U) *
        (v.map fun p => latticeField p.1 V (.bilinear p.2)).prod) = 0) :
    berezin (gaussian (onSpin chargeConj * overlap cut U) *
      column x (fun j => .bilinear (u j)) Z V) = 0 := by
  have ht := bilinear_mixture_zero V Z hZ (List.ofFn fun j => (x j,u j))
    (gaussian (onSpin chargeConj * overlap cut U))
    (fun v hv => h v (by simpa only [List.map_ofFn,Function.comp_def] using hv))
  simpa only [column,List.map_ofFn,Function.comp_def] using ht

end Paper.Occupied
