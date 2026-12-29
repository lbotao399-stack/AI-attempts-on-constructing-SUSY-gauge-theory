import XuGap.ActualStationaryAPSpinCocycle948

/-! Absolute AP sign in reflected third-axis coordinates requires
the actual endpoint cut phase, not only invariance of relative
winding parity. This is the exact original spin chart correction. -/
noncomputable section
namespace XuGap.ActualStationaryAPReflectionCut948
open scoped BigOperators
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryAPSpinCocycle948
variable {n:ℕ} [NeZero n]

def reflectIndex (r:Index):Index:=fun i=>if i=2 then -(r i) else r i

def turnSite (x:Site n):Site n:=fun i=>if i=2 then -(x i) else x i
def cut (x:ZMod n):ℤ:=if x=0 then 0 else 1

theorem val_reflect (x:ZMod n):
    ((-x).val:ℤ)+(x.val:ℤ)=(n:ℤ)*cut x:=by
  by_cases hx:x=0
  · simp [hx,cut]
  · letI:NeZero x:=⟨hx⟩
    rw [ZMod.val_neg_of_ne_zero,cut,if_neg hx,mul_one]
    exact_mod_cast Nat.sub_add_cancel (Nat.le_of_lt (ZMod.val_lt x))

omit [NeZero n] in
theorem turn_shift (x:Site n) (r:Index):
    torusShift n (turnSite x) (reflectIndex r)=turnSite (torusShift n x r):=by
  funext i
  by_cases hi:i=2 <;> simp [torusShift,turnSite,reflectIndex,hi,Int.cast_neg,neg_add,add_comm]

theorem wind_reflect (x:Site n) (r:Index) (i:Fin 4):
    wind (turnSite x) (reflectIndex r) i=
      if i=2 then -wind x r i+cut (x i)-cut (torusShift n x r i) else wind x r i:=by
  have hn:(n:ℤ)≠0:=by exact_mod_cast NeZero.ne n
  apply mul_left_cancel₀ hn
  by_cases hi:i=2
  · rw [if_pos hi,mul_sub,mul_add,mul_neg,wind_num,wind_num,turn_shift]
    simp only [turnSite,reflectIndex,hi,if_true]
    subst i
    linarith [val_reflect (x 2),val_reflect (torusShift n x r 2)]
  · rw [if_neg hi,wind_num,wind_num,turn_shift]
    simp [turnSite,reflectIndex,hi]

def cutExponent (ap:Fin 4→Bool) (x:Site n):ℤ:=if ap 2 then cut (x 2) else 0
def cutPhase (ap:Fin 4→Bool) (x:Site n):ℂ:=(-1:ℂ)^cutExponent ap x

theorem windingSum_reflect (ap:Fin 4→Bool) (x:Site n) (r:Index):
    windingSum ap (turnSite x) (reflectIndex r)=windingSum ap x r+
      cutExponent ap x-cutExponent ap (torusShift n x r)-
      2*(if ap 2 then wind x r 2 else 0):=by
  unfold windingSum cutExponent
  simp only [Fin.sum_univ_four,wind_reflect]
  norm_num
  by_cases h:ap 2=true <;> simp [h]
  all_goals ring

omit [NeZero n] in
theorem cutPhase_norm (ap:Fin 4→Bool) (x:Site n):‖cutPhase ap x‖=1:=by
  simp [cutPhase,norm_zpow]

omit [NeZero n] in
theorem cutPhase_real (ap:Fin 4→Bool) (x:Site n):star (cutPhase ap x)=cutPhase ap x:=by
  simp [cutPhase,star_zpow]

omit [NeZero n] in
theorem cutPhase_sq (ap:Fin 4→Bool) (x:Site n):cutPhase ap x*cutPhase ap x=1:=by
  unfold cutPhase cutExponent cut
  by_cases h:ap 2=true <;> simp [h]
  split <;> norm_num

theorem apSign_reflect (ap:Fin 4→Bool) (x:Site n) (r:Index):
    apSign ap (turnSite x) (reflectIndex r)=cutPhase ap x*apSign ap x r*star (cutPhase ap (torusShift n x r)):=by
  unfold apSign
  rw [windingSum_reflect]
  have he:(-1:ℂ)^(2*(if ap 2 then wind x r 2 else 0))=1:=by
    rw [zpow_mul]
    norm_num
  simp only [zpow_sub₀ (by norm_num:(-1:ℂ)≠0),zpow_add₀ (by norm_num:(-1:ℂ)≠0),he,div_one]
  change ((-1:ℂ)^windingSum ap x r*cutPhase ap x)/(cutPhase ap (torusShift n x r))=_
  rw [cutPhase_real]
  field_simp [show cutPhase ap (torusShift n x r)≠0 from norm_ne_zero_iff.mp (by rw [cutPhase_norm]; norm_num)]
  rw [show cutPhase ap x * (-1:ℂ)^windingSum ap x r * cutPhase ap (torusShift n x r) * cutPhase ap (torusShift n x r)=
    cutPhase ap x * (-1:ℂ)^windingSum ap x r * (cutPhase ap (torusShift n x r)*cutPhase ap (torusShift n x r)) by ring,cutPhase_sq,mul_one]
  ring

end XuGap.ActualStationaryAPReflectionCut948
end
#print axioms XuGap.ActualStationaryAPReflectionCut948.val_reflect
#print axioms XuGap.ActualStationaryAPReflectionCut948.wind_reflect
#print axioms XuGap.ActualStationaryAPReflectionCut948.apSign_reflect
