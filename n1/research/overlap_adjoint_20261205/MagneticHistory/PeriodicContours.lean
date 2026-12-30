import EndpointCosts
import XuGap.ActualStationaryAxialChain948
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open MeasureTheory Filter Topology Module Submodule
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config Op)
open XuGap.ActualNativeStationaryRows (RowTerm)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativePhysicalSignDefect (nativeRate)
open XuGap.ActualMagneticGraphProjector (graphC)
open XuGap.ActualStationaryHistoryProvider948 (OriginalHistory)
open XuGap.ActualStationaryCountableNative948 (NativeRows)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000
open XuGap.ActualNativeTorusWeight (Site torusShift torusShift_onto torusShift_add torusShift_zero)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeTorusWeight (indexNatLength indexNatLength_cast)
open XuGap.ActualStationaryAxialChain948 (Corner Chain edge path)

/-!
## Periodic sites in the reflected physical frame
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

theorem wind_twice (z : Index) : winding (winding z) = z := by
  funext i
  simp only [reflected_entry]
  split <;> simp

theorem wind_step (s : Step) : winding (stepVector s) = stepVector (turnStep s) := by
  funext i
  rw [reflected_entry,turned_vector]

theorem wind_plus (z w : Index) : winding (z+w) = winding z+winding w := by
  funext i
  simp only [reflected_entry,Pi.add_apply]
  split <;> ring

def liftedSite (u : Site n) (z : Index) := torusShift n u (winding z)

omit [NeZero n] in
theorem lifted_zero (u : Site n) : liftedSite u 0 = u := by
  rw [liftedSite,show winding 0 = 0 by funext i;simp [reflected_entry],torusShift_zero]

omit [NeZero n] in
theorem lifted_step (u : Site n) (z : Index) (a : Step) :
    liftedSite u (z+stepVector a) =
      torusShift n (liftedSite u z) (stepVector (turnStep a)) := by
  rw [liftedSite,liftedSite,torusShift_add,wind_plus,wind_step]

omit [NeZero n] in
theorem lifted_deck (u : Site n) (z w : Index) : liftedSite u (z+n • w) = liftedSite u z := by
  funext i
  simp only [liftedSite,torusShift,wind_plus,Pi.add_apply,reflected_entry,Pi.smul_apply]
  split <;> simp [nsmul_eq_mul]

theorem lifted_path (u : Site n) (z : Index) (p : List Step) :
    neutralSite n (endSite p ((neutralSite n).symm (liftedSite u z))) =
      liftedSite u (z+displacement stepVector p) := by
  induction p generalizing z with
  | nil => simp [displacement,endSite]
  | cons a p t =>
    rw [endSite,show neighbor ((neutralSite n).symm (liftedSite u z)) a =
      (neutralSite n).symm (liftedSite u (z+stepVector a)) by
        apply (neutralSite n).injective
        rw [←shift_neighbor,Equiv.apply_symm_apply,Equiv.apply_symm_apply,lifted_step],
      t,show displacement stepVector (a::p) = stepVector a + displacement stepVector p from
        by simp [displacement],add_assoc]
end

/-!
## Use one common gauge choice and recover its full signed winding vector
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

def axialLift (u x : Site n) : Index := winding (box_rep u x).choose

theorem axial_site (u x : Site n) : liftedSite u (axialLift u x) = x := by
  rw [liftedSite,axialLift,wind_twice]
  exact (box_rep u x).choose_spec.1

theorem axial_abs (u x : Site n) (i : Fin 4) : (axialLift u x i).natAbs ≤ boxDist u x := by
  rw [axialLift,reflected_entry]
  split
  · rw [Int.natAbs_neg]
    exact (box_rep u x).choose_spec.2 i
  exact (box_rep u x).choose_spec.2 i

theorem axial_size (z : Index) : (shortest z).length = indexNatLength z := by
  exact_mod_cast ((shortest_length z).trans (indexNatLength_cast z).symm :
    ((shortest z).length:ℝ) = (indexNatLength z:ℝ))

theorem axial_short (u x : Site n) : (shortest (axialLift u x)).length ≤ 4*boxDist u x := by
  rw [axial_size,indexNatLength]
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => axial_abs u x i)).trans_eq (by simp)

omit [NeZero n] in
theorem lifted_congr (u : Site n) (x y : Index) (h : liftedSite u x = liftedSite u y) :
    ∃ z : Index, y = x + n • z := by
  have e (i : Fin 4) : (x i : ZMod n) = (y i : ZMod n) := by
    have b := congrFun h i
    simp only [liftedSite,torusShift,reflected_entry,add_right_inj] at b
    split at b
    · simpa using b
    exact b
  choose z w using fun i => ((ZMod.intCast_eq_intCast_iff (x i) (y i) n).mp (e i)).dvd
  refine ⟨z,?_⟩
  funext i
  rw [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul]
  linarith only [w i]

def stretchPath (n : ℕ) (p : List Step) : List Step := p.flatMap (List.replicate n)

theorem stretch_disp (n : ℕ) (p : List Step) :
    displacement stepVector (stretchPath n p) = n • displacement stepVector p := by
  induction p with
  | nil => simp [displacement,stretchPath]
  | cons a p t =>
    simp only [stretchPath,List.flatMap_cons,displacement,List.map_append,List.map_replicate,
      List.sum_append,List.sum_replicate,List.map_cons,List.sum_cons,smul_add] at t ⊢
    rw [t]
end

/-!
## Lengths and reversal of genuine signed words on the largest lifted support
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

theorem disp_join (l r : List Step) : displacement stepVector (l++r) =
    displacement stepVector l + displacement stepVector r := by
  simp [displacement]

theorem disp_cost (p : List Step) : indexNatLength (displacement stepVector p) ≤ p.length := by
  induction p with
  | nil => simp [displacement,indexNatLength]
  | cons a p t =>
    have b : indexNatLength (stepVector a) = 1 := by
      rcases a with ⟨i,v⟩
      cases v <;> simp [stepVector,indexNatLength,apply_ite Int.natAbs]
    have e := XuGap.ActualNativeTorusWeight.indexLength_add_le
      (stepVector a) (displacement stepVector p)
    simp only [←indexNatLength_cast] at e
    have h : indexNatLength (stepVector a + displacement stepVector p) ≤
        indexNatLength (stepVector a) + indexNatLength (displacement stepVector p) := by
      exact_mod_cast e
    rw [show displacement stepVector (a::p) = stepVector a + displacement stepVector p
          by simp [displacement],List.length_cons]
    omega

theorem disp_radius (p : List Step) (i : Fin 4) :
    (winding (displacement stepVector p) i).natAbs ≤ p.length := by
  have b := (Finset.single_le_sum (f:=fun i => (displacement stepVector p i).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (disp_cost p)
  rw [reflected_entry]
  split <;> simpa using b

theorem stretch_length (n : ℕ) (p : List Step) :
    (stretchPath n p).length = n * p.length := by
  induction p with
  | nil => simp [stretchPath]
  | cons a p t =>
    simp only [stretchPath,List.flatMap_cons,List.length_append,List.length_replicate,
      List.length_cons,mul_add,mul_one] at t ⊢
    omega

def backWord (p : List Step) := p.reverse.map opposite

theorem back_disp (p : List Step) :
    displacement stepVector (backWord p) = -displacement stepVector p := by
  induction p with
  | nil => simp [displacement,backWord]
  | cons a p t =>
    rw [show backWord (a::p) = backWord p ++ [opposite a] by simp [backWord],
      disp_join,t]
    simp only [displacement,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    have q := XuGap.ActualMagneticSignedPaths.stepVector_opposite a
    abel_nf
    rw [eq_neg_of_add_eq_zero_right q]
    abel
end

/-!
## A closed torus word as a controlled number of square and full-period circulations
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

open XuGap.ActualStationaryAxialChain948 (path_append edge_reverse same_endpoint_corners reachable)
variable {p : List Step}

theorem back_chain (z : Index) (p : List Step) :
    path (z+displacement stepVector p) (backWord p) = -path z p := by
  induction p generalizing z with
  | nil => simp [path,backWord]
  | cons a p t =>
    rw [show backWord (a::p) = backWord p ++ [opposite a] by simp [backWord],
      path_append,show displacement stepVector (a::p) = stepVector a+displacement stepVector p
        by simp [displacement],←add_assoc,t,back_disp,add_neg_cancel_right,path,
        edge_reverse,path,path,add_zero]
    abel

theorem length_scale (n : ℕ) (z : Index) :
    indexNatLength (n • z) = n * indexNatLength z := by
  unfold indexNatLength
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]

omit [NeZero n] in
theorem filled_word (b : liftedSite u (displacement stepVector p) = u) :
    ∃ (v : List Step) (t : List Corner),
      n*v.length ≤ p.length ∧ t.length ≤ 2*p.length^2 ∧
      (∀ e ∈ t, reachable 0 e.site p.length) ∧
      XuGap.ActualStationaryAxialChain948.CornerList.read t =
        path 0 p - path 0 (stretchPath n v) := by
  obtain ⟨z,h⟩ := lifted_congr u 0 _ ((lifted_zero u).trans b.symm)
  rw [zero_add] at h
  have m : n*(shortest z).length ≤ p.length := by
    rw [axial_size,←length_scale,←h]
    exact disp_cost p
  have d : displacement stepVector p = displacement stepVector (stretchPath n (shortest z)) :=
    by rw [stretch_disp,shortest_end,h]
  obtain ⟨t,c,g,b⟩ := same_endpoint_corners 0 p _ d
  rw [stretch_length,max_eq_left m] at b
  rw [stretch_length] at g
  refine ⟨shortest z,t,m,?_,b,c⟩
  have e := Nat.pow_le_pow_left m 2
  omega

theorem winding_length_limit (n : ℕ) [NeZero n] (v : List Step) (u : ℕ)
    (h : n*v.length ≤ u) : v.length ≤ u :=
  le_trans (Nat.le_mul_of_pos_left _ (NeZero.pos n)) h
end

/-!
## Evaluate lifted chains on the physical torus without equating distinct winding classes
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

open XuGap.ActualStationaryAxialChain948 (path_append edge_reverse same_endpoint_corners reachable)
variable {p : List Step}

abbrev LinkValues (n : ℕ) := Site n → Fin 4 → Fin 3 → ℂ
variable {B : LinkValues n} {j : Fin 3}

def edgeForm (u : Site n) (B : LinkValues n) (j : Fin 3) : XuGap.ActualStationaryAxialChain948.Chain →ₗ[ℤ] ℂ :=
  Finsupp.linearCombination ℤ (fun p => B (liftedSite u p.1) p.2 j)

def positionStep (u : Site n) (s : Step) : Site n :=
  torusShift n u (stepVector (turnStep s))

def signedForm (B : LinkValues n) (j : Fin 3) (u : Site n) (s : Step) : ℂ :=
  if s.2 then B u s.1 j else -B (positionStep u s) s.1 j

def formPath (B : LinkValues n) (j : Fin 3) : Site n → List Step → ℂ
  | _,[] => 0
  | u,s::p => signedForm B j u s + formPath B j (positionStep u s) p

omit [NeZero n] in
theorem form_step (B : LinkValues n) (j : Fin 3) (u : Site n) (z : Index) (s : Step) :
    edgeForm u B j (XuGap.ActualStationaryAxialChain948.edge z s) = signedForm B j (liftedSite u z) s := by
  unfold edgeForm XuGap.ActualStationaryAxialChain948.edge signedForm
  split <;> simp [Finsupp.linearCombination_single,lifted_step,positionStep]

omit [NeZero n] in
theorem form_path (B : LinkValues n) (j : Fin 3) (u : Site n) (z : Index) (p : List Step) :
    edgeForm u B j (path z p) = formPath B j (liftedSite u z) p := by
  induction p generalizing z with
  | nil => simp [path,formPath]
  | cons s p t =>
    rw [path,map_add,form_step,t,lifted_step,formPath]
    rfl

omit [NeZero n] in
theorem form_period (B : LinkValues n) (j : Fin 3) (u : Site n) (z : Index) (p : List Step) :
    edgeForm u B j (path z (stretchPath n p)) =
      (p.map fun s => formPath B j (liftedSite u z) (List.replicate n s)).sum := by
  induction p generalizing z with
  | nil => simp [stretchPath,path]
  | cons s p t =>
    rw [show stretchPath n (s::p) = List.replicate n s ++ stretchPath n p by simp [stretchPath],
      path_append,map_add,form_path,t,show displacement stepVector (List.replicate n s) =
        n • stepVector s by simp [displacement],lifted_deck,List.map_cons,List.sum_cons]
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.wind_twice
#print axioms XuGap.MagneticGrid.wind_step
#print axioms XuGap.MagneticGrid.wind_plus
#print axioms XuGap.MagneticGrid.lifted_zero
#print axioms XuGap.MagneticGrid.lifted_step
#print axioms XuGap.MagneticGrid.lifted_deck
#print axioms XuGap.MagneticGrid.lifted_path
#print axioms XuGap.MagneticGrid.axial_site
#print axioms XuGap.MagneticGrid.axial_abs
#print axioms XuGap.MagneticGrid.axial_size
#print axioms XuGap.MagneticGrid.axial_short
#print axioms XuGap.MagneticGrid.lifted_congr
#print axioms XuGap.MagneticGrid.stretch_disp
#print axioms XuGap.MagneticGrid.disp_join
#print axioms XuGap.MagneticGrid.disp_cost
#print axioms XuGap.MagneticGrid.disp_radius
#print axioms XuGap.MagneticGrid.stretch_length
#print axioms XuGap.MagneticGrid.back_disp
#print axioms XuGap.MagneticGrid.back_chain
#print axioms XuGap.MagneticGrid.length_scale
#print axioms XuGap.MagneticGrid.filled_word
#print axioms XuGap.MagneticGrid.winding_length_limit
#print axioms XuGap.MagneticGrid.form_step
#print axioms XuGap.MagneticGrid.form_path
#print axioms XuGap.MagneticGrid.form_period
