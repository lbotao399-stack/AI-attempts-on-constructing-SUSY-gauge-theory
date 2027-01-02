import ShearMixedWord
import SignedSymmetry

/-! # Spin words with a common spectator on the left

The order of the spin generators is unchanged. The colour expansion
has exactly one independent colour per chiral spectator. -/
namespace Paper.Occupied
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

private theorem center_ofFn {ι : Type} (f : ι → Grassmann N)
    (hf : ∀ p Y, Y * f p = f p * Y) {j : ℕ} (v : Fin j → ι) (Y : Grassmann N) :
    Y * (List.ofFn fun i => f (v i)).prod = (List.ofFn fun i => f (v i)).prod * Y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.ofFn_succ,List.prod_cons,← mul_assoc,hf,mul_assoc,ih (fun i => v i.succ),← mul_assoc]

variable (hu : Regular U) (V : GaugeField (N*2))
    (w : List (Component N)) (hw : (w.map Prod.fst).Nodup)
    {j : ℕ} (v : Fin j → Lattice N × Bool) (hv : Function.Injective fun i => (v i).1)
    (hs : ∀ p ∈ w, ∀ i, p.1 ≠ (v i).1)
include hu hw hv hs

theorem physical_signed_spin_ofFn :
    amplitude cut U ((List.ofFn fun i => latticeField (v i).1 V (.bilinear (v i).2)).prod * word w) =
      2^j * (fiber cut U ((List.ofFn fun i => signedPair (v i)).prod * word w) / sigmaConstant N) := by
  have h := physical_spin_signed_ofFn cut U hu V w hw v hv hs
  rw [center_ofFn (fun p : Lattice N × Bool => latticeField p.1 V (.bilinear p.2))
    (fun p => physical_bilinear_commute p.1 p.2 V) v (word w),
    center_ofFn signedPair (fun p => Subalgebra.mem_center_iff.mp (signedPair_central p)) v (word w)] at h
  exact h

theorem physical_colour_spin_sum :
    amplitude cut U ((List.ofFn fun i => latticeField (v i).1 V (.bilinear (v i).2)).prod * word w) =
      2^j * ∑ c : Fin j → Fin 3,
        fiber cut U ((List.ofFn fun i => colourPair (v i,c i)).prod * word w) / sigmaConstant N := by
  rw [physical_signed_spin_ofFn cut U hu V w hw v hv hs]
  simp only [signedPair_colours,colour_expansion v colourPair,Finset.sum_mul,map_sum,Finset.sum_div]

end
end Paper.Occupied
