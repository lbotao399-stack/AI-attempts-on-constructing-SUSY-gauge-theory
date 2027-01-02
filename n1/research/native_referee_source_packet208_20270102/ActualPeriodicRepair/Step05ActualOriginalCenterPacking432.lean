import Step05ActualOriginalCenterRadius432
import Mathlib.Tactic

/-! Original packing bound for actual H-separated centers in the
actual 1000H-neighbor window. Integer chart offset bins of size H
are only a counting device, not any replacement of the actual
original cubes. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
noncomputable section
variable {n:ℕ}[NeZero n]

def actualRadiusNearCenters432 (H:ℕ)(centers:Finset (Site n))(x:Site n):Finset (Site n):=
  centers.filter (fun y=>nativeSupDist x y≤1000*H)

def actualPackingCoordinate432 (H:ℕ)(x y:Site n)(j:Fin 4):ℕ:=
  (actualNearOffset432 x y j+(1000*H:ℤ)).toNat

theorem actualPackingCoordinateBounds432 (H:ℕ)(x y:Site n)
    (hy:nativeSupDist x y≤1000*H)(j:Fin 4):
    ((actualPackingCoordinate432 H x y j:ℕ):ℤ)=
      actualNearOffset432 x y j+(1000*H:ℤ) ∧
    actualPackingCoordinate432 H x y j≤2000*H:=by
  have hv:|actualNearOffset432 x y j|≤(1000*H:ℤ):=
    ((actualNearOffsetSpec432 x y).2 j).trans (by exact_mod_cast hy)
  have hh:=abs_le.mp hv
  have h0:0≤actualNearOffset432 x y j+(1000*H:ℤ):=by omega
  have he:((actualPackingCoordinate432 H x y j:ℕ):ℤ)=
      actualNearOffset432 x y j+(1000*H:ℤ):=Int.toNat_of_nonneg h0
  refine ⟨he,?_⟩
  have hb : (actualPackingCoordinate432 H x y j : ℤ) ≤ ((2000*H : ℕ) : ℤ) := by
    rw [he]
    push_cast
    omega
  exact_mod_cast hb

def actualPackingBin432 (H:ℕ)(x y:Site n)(j:Fin 4):ℕ:=
  actualPackingCoordinate432 H x y j/H

theorem actualPackingBinBound432 (H:ℕ)(hH:0<H)(x y:Site n)
    (hy:nativeSupDist x y≤1000*H)(j:Fin 4):
    actualPackingBin432 H x y j<2001:=by
  unfold actualPackingBin432
  apply (Nat.div_lt_iff_lt_mul hH).mpr
  have hh:actualPackingCoordinate432 H x y j≤2000*H:=
    (actualPackingCoordinateBounds432 H x y hy j).2
  nlinarith

def actualPackingBinMap432 (H:ℕ)(hH:0<H)(x:Site n)
    (y:{y:Site n // nativeSupDist x y≤1000*H}):Fin 4 → Fin 2001:=
  fun j=>⟨actualPackingBin432 H x y.val j,actualPackingBinBound432 H hH x y.val y.property j⟩

theorem actualSameBinOffsetGap432 (H:ℕ)(hH:0<H)(x y z:Site n)
    (hy:nativeSupDist x y≤1000*H)(hz:nativeSupDist x z≤1000*H)(j:Fin 4)
    (he:actualPackingBin432 H x y j=actualPackingBin432 H x z j):
    |actualNearOffset432 x z j-actualNearOffset432 x y j|≤(H:ℤ):=by
  let u:=actualPackingCoordinate432 H x y j
  let v:=actualPackingCoordinate432 H x z j
  have hEq:u/H=v/H:=he
  have hu:=Nat.mod_add_div u H
  have hv:=Nat.mod_add_div v H
  rw [←hEq] at hv
  have huR:=Nat.mod_lt u hH
  have hvR:=Nat.mod_lt v hH
  have hDiff1:u≤v+H:=by omega
  have hDiff2:v≤u+H:=by omega
  have hU:((u:ℕ):ℤ)=actualNearOffset432 x y j+(1000*H:ℤ):=
    (actualPackingCoordinateBounds432 H x y hy j).1
  have hV:((v:ℕ):ℤ)=actualNearOffset432 x z j+(1000*H:ℤ):=
    (actualPackingCoordinateBounds432 H x z hz j).1
  have hd1:(u:ℤ)≤(v:ℤ)+(H:ℤ):=by exact_mod_cast hDiff1
  have hd2:(v:ℤ)≤(u:ℤ)+(H:ℤ):=by exact_mod_cast hDiff2
  exact abs_le.mpr ⟨by omega,by omega⟩

theorem actualSameBinsDistance432 (H:ℕ)(hH:0<H)(x y z:Site n)
    (hy:nativeSupDist x y≤1000*H)(hz:nativeSupDist x z≤1000*H)
    (he:∀j,actualPackingBin432 H x y j=actualPackingBin432 H x z j):
    nativeSupDist y z≤H:=by
  classical
  apply Nat.find_min' (existsRadius y z)
  refine ⟨actualNearOffset432 x z-actualNearOffset432 x y,?_,?_⟩
  · funext j
    have hh:=congrFun (actualNearOffsetSpec432 x y).1 j
    have hh':=congrFun (actualNearOffsetSpec432 x z).1 j
    change x j+(actualNearOffset432 x y j:ZMod n)=y j at hh
    change x j+(actualNearOffset432 x z j:ZMod n)=z j at hh'
    simp only [torusShift,Pi.sub_apply,Int.cast_sub]
    rw [←hh,←hh']
    abel
  · intro j;exact actualSameBinOffsetGap432 H hH x y z hy hz j (he j)

theorem actualNearCentersPacking432 (H:ℕ)(hH:0<H)(centers:Finset (Site n))(x:Site n)
    (hsep:∀y∈centers,∀z∈centers,y≠z → H<nativeSupDist y z):
    (actualRadiusNearCenters432 H centers x).card≤4001^4:=by
  classical
  let B:=actualRadiusNearCenters432 H centers x
  let f:↥B → (Fin 4 → Fin 2001):=fun y=>
    actualPackingBinMap432 H hH x
      ⟨y.val,(Finset.mem_filter.mp y.property).2⟩
  have hf:Function.Injective f:=by
    intro y z h
    apply Subtype.ext
    by_contra hne
    have hb:∀j,actualPackingBin432 H x y.val j=
        actualPackingBin432 H x z.val j:=fun j=>congrArg Fin.val (congrFun h j)
    have hd:=actualSameBinsDistance432 H hH x y.val z.val
      (Finset.mem_filter.mp y.property).2 (Finset.mem_filter.mp z.property).2 hb
    exact (not_lt_of_ge hd) (hsep y.val (Finset.mem_filter.mp y.property).1
      z.val (Finset.mem_filter.mp z.property).1 hne)
  have hc:=Fintype.card_le_of_injective f hf
  have hb:B.card≤2001^4:=by simpa [Fintype.card_pi] using hc
  exact hb.trans (by norm_num)

theorem actualEarlierCentersPacking432 (H:ℕ)(hH:0<H)
    (centers:Finset (Site n))(cc:Site n → ℕ)(x:Site n)
    (hsep:∀y∈centers,∀z∈centers,y≠z → H<nativeSupDist y z):
    (actualRadiusEarlier432 (1000*H) centers cc x).card≤4001^4:=by
  apply (Finset.card_le_card (s:=
      actualRadiusEarlier432 (1000*H) centers cc x)
      (t:=actualRadiusNearCenters432 H centers x) ?_).trans
    (actualNearCentersPacking432 H hH centers x hsep)
  intro y hy
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
    (Finset.mem_filter.mp hy).2.2⟩

#print axioms actualNearCentersPacking432
#print axioms actualEarlierCentersPacking432
end
end XuGap.ActualRepairInstructionOrbit851
