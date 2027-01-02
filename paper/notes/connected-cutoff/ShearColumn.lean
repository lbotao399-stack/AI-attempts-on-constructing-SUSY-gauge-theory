import ShearMixedWord
import Retuned

/-! # Exact separated columns in the original order, for any mixing matrix -/
set_option maxRecDepth 5000
set_option maxHeartbeats 300000
namespace Paper.Occupied
open ConnectedCutoff
noncomputable section
variable {N : ℕ+}

def shearField (x : Lattice N) (V : GaugeField (N*2)) : Field → Grassmann N
  | .bilinear u => plainBilinear x u
  | .strength ρ σ α => latticeField x V (.strength ρ σ α)

theorem shearField_bilinear (x : Lattice N) (V : GaugeField (N*2)) (u : Bool) :
    shearField x V (.bilinear u) = (2:ℂ) • signedPair (x,u) := by
  rw [shearField,signedPair_eq,smul_smul,show (2:ℂ)*(1/2) = 1 by norm_num,one_smul]

def shearColumn {j : ℕ} (x : Fin j → Lattice N) (l : Fin j → Field)
    (Z : Matrix Field Field ℂ) (V : GaugeField (N*2)) : Grassmann N :=
  (List.ofFn fun i => ∑ a, Z (l i) a • shearField (x i) V a).prod

private theorem prod_center_mul {ι : Type} (f : ι → Grassmann N)
    (hf : ∀ p Y, Y * f p = f p * Y) (v : List ι) (Y S : Grassmann N) :
    Y * ((v.map f).prod * S) = (v.map f).prod * (Y * S) := by
  induction v with
  | nil => simp
  | cons p v ih =>
    rw [List.map_cons,List.prod_cons,mul_assoc (f p),← mul_assoc Y,hf,
      mul_assoc,ih,← mul_assoc]

private theorem plain_comm (V : GaugeField (N*2)) (p : Lattice N × Bool) (Y : Grassmann N) :
    Y * plainBilinear p.1 p.2 = plainBilinear p.1 p.2 * Y := by
  have h := physical_bilinear_commute p.1 p.2 V Y
  change Y * (plainBilinear p.1 p.2 - 6 • 1) = (plainBilinear p.1 p.2 - 6 • 1) * Y at h
  rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul] at h
  exact sub_left_inj.mp h

private theorem spin_site_append {ι : Type} (r v p : List ι) (x : ι)
    (h : (r ++ v ++ x::p).Nodup) : (r ++ [x] ++ v ++ p).Nodup := by
  rw [List.append_assoc] at h
  simp only [List.append_assoc,List.singleton_append]
  exact ((List.perm_middle (a:=x) (l₁:=v) (l₂:=p)).append_left r).nodup_iff.mp h

variable (cut : Lattice N) (U : GaugeField N) (V : GaugeField (N*2))
private theorem extend_column (F G : Grassmann N →ₗ[ℂ] ℂ)
    (h : ∀ (w : List (Component N)), (w.map Prod.fst).Nodup →
      ∀ (v : List (Lattice N × Bool)), (v.map Prod.fst).Nodup →
      List.Disjoint (w.map Prod.fst) (v.map Prod.fst) →
      F (word w * (v.map fun p => plainBilinear p.1 p.2).prod) =
      G (word w * (v.map fun p => latticeField p.1 V (.bilinear p.2)).prod))
    (Z : Matrix Field Field ℂ) (w : List (Component N)) (v : List (Lattice N × Bool))
    (s : List (Lattice N × Field)) (hs : (w.map Prod.fst ++ v.map Prod.fst ++ s.map Prod.fst).Nodup) :
    F (word w * ((v.map fun p => plainBilinear p.1 p.2).prod *
      (s.map fun p => ∑ a, Z p.2 a • shearField p.1 V a).prod)) =
    G (word w * ((v.map fun p => latticeField p.1 V (.bilinear p.2)).prod *
      (s.map fun p => ∑ a, Z p.2 a • latticeField p.1 V a).prod)) := by
  induction s generalizing w v with
  | nil =>
    rw [List.map_nil,List.append_nil,List.nodup_append] at hs
    simp only [List.map_nil,List.prod_nil,mul_one]
    exact h w hs.1 v hs.2.1 (fun _ h₁ h₂ => hs.2.2 _ h₁ _ h₂ rfl)
  | cons p s ih =>
    rw [List.map_cons] at hs
    simp only [List.map_cons,List.prod_cons,Finset.sum_mul,Finset.mul_sum,
      mul_smul_comm,smul_mul_assoc,map_sum,map_smul]
    refine Finset.sum_congr rfl fun a _ => congrArg (Z p.2 a • ·) ?_
    cases a with
    | bilinear u =>
      have hd : (w.map Prod.fst ++ (v ++ [(p.1,u)]).map Prod.fst ++ s.map Prod.fst).Nodup := by
        simpa only [List.map_append,List.map_singleton,List.append_assoc,List.singleton_append] using hs
      simpa only [List.map_append,List.map_singleton,List.prod_append,List.prod_singleton,mul_assoc,
        shearField] using ih w (v ++ [(p.1,u)]) hd
    | strength ρ σ α =>
      have hp : latticeField p.1 V (.strength ρ σ α) =
          ∑ a, fieldStrength V p.1 ρ σ a • gen (p.1,α,a) := rfl
      simp only [shearField,hp,Finset.sum_mul,Finset.mul_sum,mul_smul_comm,
        smul_mul_assoc,map_sum,map_smul]
      refine Finset.sum_congr rfl fun a _ => congrArg (fieldStrength V p.1 ρ σ a • ·) ?_
      have hd : ((w ++ [(p.1,α,a)]).map Prod.fst ++ v.map Prod.fst ++ s.map Prod.fst).Nodup := by
        rw [List.map_append,List.map_singleton]
        exact spin_site_append _ _ _ _ hs
      have he := ih (w ++ [(p.1,α,a)]) v hd
      rw [word_append,word_single,mul_assoc (word w),mul_assoc (word w),
        prod_center_mul _ (plain_comm V) v (gen (p.1,α,a)),
        prod_center_mul (fun q : Lattice N × Bool => latticeField q.1 V (.bilinear q.2))
          (fun q => physical_bilinear_commute q.1 q.2 V) v (gen (p.1,α,a))] at he
      exact he

theorem fiber_shear_column {j : ℕ} (x : Fin j → Lattice N) (hx : Function.Injective x)
    (l : Fin j → Field) (Z : Matrix Field Field ℂ) :
    fiber cut U (shearColumn x l Z V) =
      body (partialIntegral (subst first (gaussianOn (-onSpin (N:=N) chargeConj)))) *
        berezin (gaussian (onSpin chargeConj * overlap cut U) * column x l Z V) := by
  let G := body (partialIntegral (subst first (gaussianOn (-onSpin (N:=N) chargeConj)))) •
    (berezin (N:=N) ∘ₗ LinearMap.mulLeft ℂ (gaussian (onSpin chargeConj * overlap cut U)))
  let s := List.ofFn fun i => (x i,l i)
  have hs : (s.map Prod.fst).Nodup := by
    unfold s
    rw [List.map_ofFn]
    exact List.nodup_ofFn_ofInjective hx
  have h := extend_column V (fiber cut U) G (fiber_mixed_word cut U V) Z [] [] s hs
  simp only [s,List.map_nil,word,List.prod_nil,one_mul,List.map_ofFn,Function.comp_def] at h
  exact h

theorem physical_shear_column (hu : Regular U) {j : ℕ}
    (x : Fin j → Lattice N) (hx : Function.Injective x) (l : Fin j → Field)
    (Z : Matrix Field Field ℂ) :
    fiber cut U (shearColumn x l Z V) / sigmaConstant N =
      amplitude cut U (column x l Z V) := by
  rw [div_eq_iff sigmaConstant_ne,fiber_shear_column cut U V x hx,
    ← physical_reading cut U hu,sigmaConstant]
  ring
end
end Paper.Occupied
