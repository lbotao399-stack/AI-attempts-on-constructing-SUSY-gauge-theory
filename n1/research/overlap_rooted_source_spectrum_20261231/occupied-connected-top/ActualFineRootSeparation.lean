import ActualMarkedProducts
import XuGap.ActualNativeTorusWeight
import Mathlib.Data.ZMod.ValMinAbs

/-! Exact geometry of the author's retained sampling and actual hard-two
fine root. Euclidean separation alone is insufficient across a torus
seam; an interior margin gives the correct physical lower bound. -/
namespace Step17Source.Occupied.ConnectedTop
noncomputable section
open scoped BigOperators
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights

variable (N : ℕ+)

theorem fineSite_centered (x : Paper.Lattice N) (i : Fin 4) :
    Paper.fineSite x i =
      ((2*(x i).valMinAbs+1 : ℤ) : ZMod (N*2 : ℕ+).val) := by
  have he : (((x i).val : ℤ) : ZMod N.val) = ((x i).valMinAbs : ZMod N.val) := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.coe_valMinAbs]
  obtain ⟨q,hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  unfold Paper.fineSite
  rw [← Int.cast_natCast]
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  refine ⟨q,?_⟩
  push_cast
  change 2*(x i).valMinAbs+1 - (2*((x i).val:ℤ)+1) = (N.val:ℤ)*2*q
  linarith [hq]

theorem fine_shift_time_lift (x y : Paper.Lattice N) (r : Index)
    (h : torusShift (N*2 : ℕ+).val (Paper.fineSite x) r = Paper.fineSite y) (i : Fin 4) :
    ∃ q : ℤ, r i = 2*((y i).valMinAbs-(x i).valMinAbs)+2*(N.val:ℤ)*q := by
  have e := congrFun h i
  change Paper.fineSite x i + (r i : ZMod (N*2 : ℕ+).val) = Paper.fineSite y i at e
  rw [fineSite_centered N,fineSite_centered N,←Int.cast_add] at e
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e
  refine ⟨-k,?_⟩
  change 2*(y i).valMinAbs+1-(2*(x i).valMinAbs+1+r i)=(N.val:ℤ)*2*k at hk
  linarith

/-- For all true lifted connector displacements between the physical
retained roots, min(δ,2η) is a lower bound for their *fine* length times
a/2, including nonminimal windings. The fine lattice has spacing a/2. -/
theorem fine_root_shift_separated (a δ η : ℝ) (ha : 0<a) (_hη : 0<η)
    (x y : Paper.Lattice N) (i : Fin 4)
    (hsep : δ ≤ |Paper.position a y i-Paper.position a x i|)
    (hx : |Paper.position a x i| ≤ a*(N.val:ℝ)/2-η)
    (hy : |Paper.position a y i| ≤ a*(N.val:ℝ)/2-η)
    (r : Index) (hr : torusShift (N*2 : ℕ+).val (Paper.fineSite x) r = Paper.fineSite y) :
    min δ (2*η) ≤ a/2 * |(r i:ℝ)| := by
  obtain ⟨q,hq⟩ := fine_shift_time_lift N x y r hr i
  have hqreal : (r i:ℝ) =
      2*((y i).valMinAbs-(x i).valMinAbs : ℝ)+2*(N.val:ℝ)*(q:ℝ) := by
    exact_mod_cast hq
  have he : a/2*(r i:ℝ) =
      (Paper.position a y i-Paper.position a x i) + a*(N.val:ℝ)*(q:ℝ) := by
    change a/2*(r i:ℝ) = (a*((y i).valMinAbs:ℝ)-a*((x i).valMinAbs:ℝ))+
      a*(N.val:ℝ)*(q:ℝ)
    rw [hqreal]
    ring
  have hab : a/2*|(r i:ℝ)| = |a/2*(r i:ℝ)| := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤a/2)]
  rw [hab,he]
  by_cases hz:q=0
  · rw [hz]
    simp only [Int.cast_zero,mul_zero,add_zero]
    exact (min_le_left _ _).trans hsep
  · have hqabs : (1:ℝ) ≤ |(q:ℝ)| := by
      have hk : 1≤q.natAbs := Int.natAbs_pos.mpr hz
      rw [←Int.cast_abs,←Nat.cast_natAbs]
      exact_mod_cast hk
    have hp : a*(N.val:ℝ)≤|a*(N.val:ℝ)*(q:ℝ)| := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤a*(N.val:ℝ))]
      simpa using mul_le_mul_of_nonneg_left hqabs (by positivity : 0≤a*(N.val:ℝ))
    have hd : |Paper.position a y i-Paper.position a x i|≤a*(N.val:ℝ)-2*η := by
      linarith [abs_sub (Paper.position a y i) (Paper.position a x i)]
    have ht := abs_sub_abs_le_abs_sub (a*(N.val:ℝ)*(q:ℝ)) (-(Paper.position a y i-Paper.position a x i))
    rw [abs_neg,sub_neg_eq_add,add_comm] at ht
    exact (min_le_right _ _).trans (by linarith)

theorem fine_root_torus_separation (a δ η : ℝ) (ha : 0<a) (hη : 0<η)
    (x y : Paper.Lattice N) (i : Fin 4)
    (hsep : δ ≤ |Paper.position a y i-Paper.position a x i|)
    (hx : |Paper.position a x i| ≤ a*(N.val:ℝ)/2-η)
    (hy : |Paper.position a y i| ≤ a*(N.val:ℝ)/2-η) :
    min δ (2*η) ≤ a/2 * (torusNatDist (N*2 : ℕ+).val (Paper.fineSite x) (Paper.fineSite y):ℝ) := by
  obtain ⟨r,hr,hl⟩ := torusNatDist_spec (N*2 : ℕ+).val (Paper.fineSite x) (Paper.fineSite y)
  have h := fine_root_shift_separated N a δ η ha hη x y i hsep hx hy r hr
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [←hl,indexNatLength_cast,indexLength]
  exact Finset.single_le_sum (fun j _=>abs_nonneg (r j:ℝ)) (Finset.mem_univ i)

end
end Step17Source.Occupied.ConnectedTop

#print axioms Step17Source.Occupied.ConnectedTop.fineSite_centered
#print axioms Step17Source.Occupied.ConnectedTop.fine_shift_time_lift
#print axioms Step17Source.Occupied.ConnectedTop.fine_root_shift_separated
#print axioms Step17Source.Occupied.ConnectedTop.fine_root_torus_separation
