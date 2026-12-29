import XuGap.ActualStationaryCoverNativeRead948
import XuGap.ActualStationaryCoverTaylorRead948

/-! Exact original 12 spin-color flattening preserves products,
powers and absolutely convergent entries. No extra factor 12
enters the unperiodized COp norm; trace factor is separate. -/
noncomputable section
namespace XuGap.ActualStationaryCoverFlatten948
open scoped BigOperators InnerProductSpace
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix
open XuGap.ActualNativePhysicalSignMatrix
variable {n:ℕ} [NeZero n]

def entryLM (a b:CIndex):COp→ₗ[ℂ]ℂ where
  toFun T:=colorEntry T a b
  map_add' T U:=colorEntry_add T U a b
  map_smul' c T:=by simp [colorEntry,inner_smul_right]

def entryCLM (a b:CIndex):COp→L[ℂ]ℂ:=
  (entryLM a b).mkContinuous 1 (fun T=>by simpa [entryLM] using colorEntry_norm T a b)

theorem colorEntry_tsum {J : Type*} (f : J → COp) (hf : Summable f) (a b:CIndex):
    colorEntry (∑' j, f j) a b = ∑' j, colorEntry (f j) a b :=
  (entryCLM a b).map_tsum hf

theorem flatten_pow (B:Matrix (Site n) (Site n) COp) (j:ℕ):
    flatten (B^j)=(flatten B)^j:=by
  induction j with
  | zero=>rw [pow_zero,pow_zero];exact flatten_one
  | succ j ih=>rw [pow_succ,pow_succ,←ih];exact flatten_mul (B^j) B

omit [NeZero n] in
theorem flatten_tsum (f : ℕ → Site n → Site n → COp) (hf : ∀ x y, Summable (fun j => f j x y)) :
    flatten (fun x y => ∑' j : ℕ, f j x y) = fun a b => ∑' j : ℕ, flatten (f j) a b := by
  ext a b
  exact colorEntry_tsum (fun j=>f j a.1 b.1) (hf a.1 b.1) a.2 b.2

end XuGap.ActualStationaryCoverFlatten948
end
#print axioms XuGap.ActualStationaryCoverFlatten948.colorEntry_tsum
#print axioms XuGap.ActualStationaryCoverFlatten948.flatten_pow
#print axioms XuGap.ActualStationaryCoverFlatten948.flatten_tsum
