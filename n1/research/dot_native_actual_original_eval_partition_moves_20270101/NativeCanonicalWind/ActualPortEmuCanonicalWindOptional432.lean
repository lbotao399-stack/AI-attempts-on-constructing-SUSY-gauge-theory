import ActualPortEmuDressedSourceLight432
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Rush
open scoped Classical BigOperators
theorem actualPortEmuCanonicalWind432 {N:Side}(o x:Site N):
    wind o (natural x-natural o)=1:=by
  unfold wind
  rw [show natural o+(natural x-natural o)=natural x by abel]
  have he:periods N (natural x)=0:=by
    funext i
    change (Int.ofNat (x i).val)/(Int.ofNat N.val)=0
    exact Int.ediv_eq_zero_of_lt (Int.ofNat_nonneg _) (Int.ofNat_lt.mpr (ZMod.val_lt (x i)))
  rw [he]
  simp [fee]

end Paper
#print axioms Paper.actualPortEmuCanonicalWind432
