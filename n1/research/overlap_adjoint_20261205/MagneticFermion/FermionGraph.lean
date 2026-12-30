import CellChoice
import HeldNorm
import FermionExterior
import FermionTransfer

/-!
# The ordered reading in the physical plus line for an arbitrary graph correction
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Submodule Filter Topology MeasureTheory
variable {n m k r K : ℕ} [NeZero n] {U : Config n} {B : ℝ} {s : Selection}
variable {d : Band U B} {Z : Reading d m} {u v : Fields n}
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000

def phase (Z : Reading d m) (u v : Fields n) :=
  ⟪filled (fourColumns u v ++ columns Z.R),plusKet n⟫_ℂ

def oriented (Z : Reading d m) (u v : Fields n) :=
  phase Z u v • filled (graphColumns Z)

theorem end_line (o : Ordered Z) (p : PairedRead d.F u v) (l : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0) :
    filled (fourColumns u v ++ columns Z.R) = conj (phase Z u v) • plusKet n ∧
    ‖phase Z u v‖ = 1 := by
  obtain ⟨_,a,ea⟩ := plus_choice n
  obtain ⟨w,_,h⟩ := bare_end o a (fourColumns u v)
    (by simp [fourColumns,pair_plus _ p.left.2,pair_plus _ p.right.2]; exact ⟨p.left.2,p.right.2⟩)
    (by simp [fourColumns,p.un,p.vn,fieldJ_norm])
    (by simpa [fourColumns,add_comm] using l)
  have z := right_complete o ne p.left p.right p.un p.vn p.uv p.uj
  rw [h,norm_smul,roster_norm,mul_one] at z
  have e : phase Z u v = conj w := by
    rw [phase,h,ea,inner_smul_left,inner_self_eq_norm_sq_to_K,roster_norm]
    simp
  rw [e,Complex.norm_conj,starRingEnd_self_apply,z,ea]
  exact ⟨h,rfl⟩

theorem oriented_word (o : Ordered Z) (p : PairedRead d.F u v) (l : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0) (w : List (Source n)) :
    markedEntry Z (fourColumns u v) w =
      ⟪plusKet n,letters (initialLetter d) w (oriented Z u v)⟫_ℂ := by
  rw [markedEntry,(end_line o p l ne).1,inner_smul_left,starRingEnd_self_apply,
    oriented,map_smul,inner_smul_right]

theorem oriented_sum (o : Ordered Z) (p : PairedRead d.F u v) (l : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0) (P : WordSum n) :
    wordRead Z (fourColumns u v) P =
      ⟪plusKet n,plainAction (initialLetter d) P (oriented Z u v)⟫_ℂ := by
  induction P with
  | nil => simp [wordRead,plainAction]
  | cons z P ih =>
    change z.1 * markedEntry Z (fourColumns u v) z.2 + wordRead Z (fourColumns u v) P =
      ⟪plusKet n,z.1 • letters (initialLetter d) z.2 (oriented Z u v) +
        plainAction (initialLetter d) P (oriented Z u v)⟫_ℂ
    rw [inner_add_right,inner_smul_right,oriented_word o p l ne,ih]

theorem patch_sum (g : ready s B n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (o : Ordered Z) (p : PairedRead d.F u v) (P : WordSum n) :
    wordRead Z (fourColumns u v) P =
      ⟪plusKet n,plainAction (initialLetter d) P (oriented Z u v)⟫_ℂ := by
  obtain ⟨_,l,_,j,_⟩ := native_pair s g d q
  rw [reading_size d Z] at l
  exact oriented_sum o p l (injective_det Z j) P

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.end_line
#print axioms XuGap.MagneticGrid.Centered.oriented_word
#print axioms XuGap.MagneticGrid.Centered.oriented_sum
#print axioms XuGap.MagneticGrid.Centered.patch_sum

/-!
# The oriented full graph has a positive reduced determinant in the original plus bra
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Submodule Filter Topology MeasureTheory
variable {n m k r K : ℕ} [NeZero n] {U : Config n} {B : ℝ} {s : Selection}
variable {d : Band U B} {Z : Reading d m} {u v : Fields n}
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000

def complete (u v : Fields n) (x : State n) := insertField u
  (insertField (gridJ physicalJ u) (insertField v (insertField (gridJ physicalJ v) x)))

omit [NeZero n] in
theorem complete_list (u v : Fields n) (l : List (Fields n)) :
    complete u v (filled l) = filled (fourColumns u v ++ l) := rfl

omit [NeZero n] in
theorem complete_smul (u v : Fields n) (z : ℂ) (x : State n) :
    complete u v (z • x) = z • complete u v x := by simp [complete]

theorem projected_graph (Z : Reading d m) :
    filled ((graphColumns Z).map fun x => ((physicalPlus n).orthogonalProjection x : Fields n)) =
      Z.D.det • filled (columns Z.R) := by
  rw [←slater_det,graphColumns,columns,List.map_ofFn,List.map_ofFn]
  apply congrArg filled
  apply congrArg List.ofFn
  funext j
  have h := Z.read (Pi.single j 1)
  rw [Matrix.mulVec_single_one] at h
  exact h.symm

theorem complete_projection (Z : Reading d m) (p : PairedRead d.F u v) (o : Ordered Z)
    (ne : Z.D.det ≠ 0) :
    ⟪filled (fourColumns u v ++ columns Z.R),complete u v (filled (graphColumns Z))⟫_ℂ =
      Z.D.det := by
  let b := fourColumns u v ++ columns Z.R
  have t : ∀ x ∈ fourColumns u v, x ∈ physicalPlus n := by
    simp [fourColumns,pair_plus _ p.left.2,pair_plus _ p.right.2]
    exact ⟨p.left.2,p.right.2⟩
  have mem (x) (hx : x ∈ b) : x ∈ physicalPlus n :=
    (List.mem_append.mp hx).elim (t x) (right_plus o x)
  have pr (x) (hx : x ∈ b) (y : Fields n) :
      ⟪x,y⟫_ℂ = ⟪x,((physicalPlus n).orthogonalProjection y : Fields n)⟫_ℂ := by
    rw [← (physicalPlus n).inner_orthogonalProjection_left_eq_right,
      orthogonalProjection_eq_self_iff.mpr (mem x hx)]
  have h := keep_pairings b _ pr (fourColumns u v) (graphColumns Z)
  rw [complete_list,h,←complete_list u v (List.map _ (graphColumns Z)),projected_graph,complete_smul,complete_list,
    inner_smul_right,inner_self_eq_norm_sq_to_K,
    right_complete o ne p.left p.right p.un p.vn p.uv p.uj]
  simp

theorem complete_read (o : Ordered Z) (p : PairedRead d.F u v)
    (l : m+4 = 6*n^4) (ne : Z.D.det ≠ 0) :
    ⟪plusKet n,complete u v (oriented Z u v)⟫_ℂ = Z.D.det := by
  have h := complete_projection Z p o ne
  rw [(end_line o p l ne).1,inner_smul_left,starRingEnd_self_apply] at h
  rw [oriented,complete_smul,inner_smul_right,h]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.complete_list
#print axioms XuGap.MagneticGrid.Centered.complete_smul
#print axioms XuGap.MagneticGrid.Centered.projected_graph
#print axioms XuGap.MagneticGrid.Centered.complete_projection
#print axioms XuGap.MagneticGrid.Centered.complete_read

/-!
# The orientation is the canonical occupied vector times its full graph norm
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Submodule Filter Topology MeasureTheory
variable {n m k r K : ℕ} [NeZero n] {U : Config n} {B : ℝ} {s : Selection}
variable {d : Band U B} {Z : Reading d m} {u v : Fields n}
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000

omit [NeZero n] in
theorem on_line {P : Submodule ℂ (Fields n)} (a : Roster P k) (l : List (Fields n))
    (e : l.length = finrank ℂ P) (p : ∀ x ∈ l, x ∈ P) :
    ∃ z : ℂ, filled l = z • a.ket := by
  have h := e.trans (roster_size a)
  let y := l.get ∘ (Fin.cast h.symm)
  have t : List.ofFn y = l := by
    unfold y
    exact List.ext_getElem (by simpa using h.symm) fun i h₁ h₂ => by simp [Function.comp_def]
  obtain ⟨c,g⟩ := roster_line a y (fun j => p (y j) (List.get_mem l _))
  exact ⟨c,t ▸ g⟩

theorem graph_line (Z : Reading d m) (a : Roster (occupied d.F) k) :
    ∃ z : ℂ, filled (graphColumns Z) = z • a.ket := by
  apply on_line a
  · rw [reading_size d Z,graphColumns,List.length_map,columns,List.length_ofFn]
  · intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    rw [(band_graph d).2.1]
    exact LinearMap.mem_range_self _ _

theorem complete_sign (a : Roster (occupied d.F) k) (u v : Fields n) :
    ⟪plusKet n,complete u v a.ket⟫_ℂ =
      (‖⟪plusKet n,complete u v a.ket⟫_ℂ‖:ℂ) := by
  obtain ⟨_,b,h⟩ := plus_choice n
  have e : complete u v a.ket = ((a.add v).add u).ket := by
    rw [bare_front,bare_front]; rfl
  rw [h,e]
  exact bare_sign _ _ b.orth

omit [NeZero n] in
theorem factor_sign {x y : ℂ} (t : x * y = (‖x * y‖:ℂ)) (ne : x * y ≠ 0)
    (p : y = (‖y‖:ℂ)) : x = (‖x‖:ℂ) := by
  apply mul_right_cancel₀ (right_ne_zero_of_mul ne)
  rw [norm_mul,Complex.ofReal_mul,←p] at t
  exact t

theorem canonical (o : Ordered Z) (p : PairedRead d.F u v) (l : m + 4 = 6*n^4)
    (ne : Z.D.det ≠ 0) (a : Roster (occupied d.F) k) :
    oriented Z u v = (‖filled (graphColumns Z)‖:ℂ) • a.ket := by
  obtain ⟨z,h⟩ := graph_line Z a
  have t := complete_read o p l ne
  rw [oriented,h,smul_smul,complete_smul,inner_smul_right] at t
  have y := factor_sign (x:=phase Z u v * z) (y:=⟪plusKet n,complete u v a.ket⟫_ℂ)
    (by rw [t]; exact reading_sign Z o) (by rw [t]; exact ne) (complete_sign a u v)
  rw [norm_mul,(end_line o p l ne).2,one_mul] at y
  rw [oriented,h,norm_smul,roster_norm,mul_one,smul_smul,y]

theorem canonical_patch (g : ready s B n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (o : Ordered Z) (p : PairedRead d.F u v) (a : Roster (occupied d.F) k) (w : WordSum n) :
    wordRead Z (fourColumns u v) w =
      ⟪plusKet n,plainAction (initialLetter d) w ((‖filled (graphColumns Z)‖:ℂ) • a.ket)⟫_ℂ := by
  obtain ⟨_,l,_,j,_⟩ := native_pair s g d q
  rw [reading_size d Z] at l
  rw [patch_sum g q o p,canonical o p l (injective_det Z j) a]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.on_line
#print axioms XuGap.MagneticGrid.Centered.graph_line
#print axioms XuGap.MagneticGrid.Centered.complete_sign
#print axioms XuGap.MagneticGrid.Centered.factor_sign
#print axioms XuGap.MagneticGrid.Centered.canonical
#print axioms XuGap.MagneticGrid.Centered.canonical_patch

/-!
# The uncorrected input determinant in the moving graph is exactly one
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Submodule Filter Topology MeasureTheory
variable {n m k r K : ℕ} [NeZero n] {U : Config n} {B : ℝ} {s : Selection}
variable {d : Band U B} {Z : Reading d m} {u v : Fields n}
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000

def input (Z : Reading d m) := filled (columns Z.L)

theorem left_member (Z : Reading d m) (i : Fin m) :
    Z.L (Pi.single i 1) ∈ occupied d.H := by
  rw [←Z.source]
  exact LinearMap.mem_range_self _ _

theorem fixed_left (Z : Reading d m) (i : Fin m) :
    onFields d.H (Z.L (Pi.single i 1)) = Z.L (Pi.single i 1) := by
  obtain ⟨u,e⟩ := left_member Z i
  rw [←e,onFields_mul,d.hh]

theorem left_orth (o : Ordered Z) (i j : Fin m) :
    ⟪Z.L (Pi.single i 1),Z.L (Pi.single j 1)⟫_ℂ = if i = j then 1 else 0 := by
  rw [left_metric,o.coordinate,Pi.single_apply]

theorem input_unit (o : Ordered Z) : ‖input Z‖ = 1 := by
  apply filled_norm
  · intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    rw [← Z.same,right_norm o]
  apply List.pairwise_ofFn.mpr
  intro i j e
  rw [left_orth o,if_neg e.ne]

theorem input_read (o : Ordered Z) :
    ⟪input Z,filled (graphColumns Z)⟫_ℂ = 1 := by
  have c (u) (hu : u ∈ columns Z.L) (v) : ⟪u,v⟫_ℂ = ⟪u,onFields d.H v⟫_ℂ := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    have a := onFields_star d.H (Z.L (Pi.single i 1)) v
    rwa [fixed_left,d.hH] at a
  have h := keep_pairings (columns Z.L) _ c [] (graphColumns Z)
  have p : (graphColumns Z).map (onFields d.H) = columns Z.L := by
    rw [graphColumns,List.map_map]
    refine Eq.trans ?_ (List.map_id _)
    apply List.map_congr_left
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    rw [Function.comp_apply,onFields_mul,mul_add,d.hh,d.hc,add_zero,fixed_left]
    rfl
  rw [List.nil_append,List.nil_append,p] at h
  change ⟪input Z,_⟫_ℂ = ⟪input Z,input Z⟫_ℂ at h
  rw [h,inner_self_eq_norm_sq_to_K,input_unit o]
  simp

theorem graph_gain_one (o : Ordered Z) :
    1 ≤ ‖filled (graphColumns Z)‖ := by
  have h : ‖⟪input Z,filled (graphColumns Z)⟫_ℂ‖ ≤ ‖input Z‖ * ‖filled (graphColumns Z)‖ :=
    norm_inner_le_norm (input Z) (filled (graphColumns Z))
  rwa [input_read o,input_unit o,norm_one,one_mul] at h

theorem input_nonzero (o : Ordered Z) (p : PairedRead d.F u v) (l : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0) : ⟪input Z,oriented Z u v⟫_ℂ ≠ 0 := by
  rw [oriented,inner_smul_right,input_read o,mul_one]
  exact norm_ne_zero_iff.mp (by rw [(end_line o p l ne).2]; exact one_ne_zero)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.left_member
#print axioms XuGap.MagneticGrid.Centered.fixed_left
#print axioms XuGap.MagneticGrid.Centered.left_orth
#print axioms XuGap.MagneticGrid.Centered.input_unit
#print axioms XuGap.MagneticGrid.Centered.input_read
#print axioms XuGap.MagneticGrid.Centered.graph_gain_one
#print axioms XuGap.MagneticGrid.Centered.input_nonzero

/-!
# Cyclicity of each vector with nonzero vacuum overlap for the excitation operators
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open Submodule
variable [DecidableEq ι] [Fintype ι] (F : Frame ι H)

omit [Fintype ι] in
theorem Frame.X_anti : exterior F.X := by
  intro i j v
  apply ext_inner_left ℂ
  intro w
  rw [inner_add_right,←F.adj,←F.adj,←F.adj,←F.adj,←inner_add_left,
      F.anti,inner_zero_left,inner_zero_right]

omit [Fintype ι] in
theorem joint_kernel {Z : ι → H →ₗ[ℂ] H} (a : exterior Z)
    (P : Submodule ℂ H) (inv : ∀ i, ∀ x ∈ P, Z i x ∈ P) (y : H) (m : y ∈ P)
    (ne : y ≠ 0) (s : Finset ι) :
    ∃ x ∈ P, x ≠ 0 ∧ ∀ i ∈ s, Z i x = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨y,m,ne,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,p,q,k⟩ := ih
    by_cases e : Z i x = 0
    · exact ⟨x,p,q,by simpa only [Finset.forall_mem_insert] using And.intro e k⟩
    refine ⟨Z i x,inv i x p,e,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|g
    · have z := a j j x
      rw [←two_smul ℂ,smul_eq_zero] at z
      exact z.resolve_left (by norm_num)
    have z := a j i x
    rwa [k j g,map_zero,add_zero] at z

variable (size : finrank ℂ H = 2^Fintype.card ι)
include size

theorem Frame.line (x : H) (e : ∀ i, F.X i x = 0) :
    x = ⟪F.Ω,x⟫_ℂ • F.Ω := by
  apply F.ext_read size
  intro l
  cases l with
  | nil => simp [ket,inner_smul_right,inner_self_eq_norm_sq_to_K,F.unit]
  | cons i l => rw [ket,F.adj,F.adj,map_smul,F.empty,smul_zero,e]

theorem Frame.cyclic (P : Submodule ℂ H)
    (inv : ∀ i, ∀ x ∈ P, F.Y i x ∈ P) {y : H} (hy : y ∈ P) (ne : ⟪F.Ω,y⟫_ℂ ≠ 0) :
    P = ⊤ := by
  letI : FiniteDimensional ℂ H :=
    Module.finite_of_finrank_pos (size.symm ▸ (by positivity : 0 < (2:ℕ)^Fintype.card ι))
  have st (i) (x) (p : x ∈ Pᗮ) : F.X i x ∈ Pᗮ := by
    apply (mem_orthogonal _ _).mpr
    intro z hz
    rw [←F.adj]
    exact (mem_orthogonal _ _).mp p _ (inv i _ hz)
  apply (orthogonal_eq_bot_iff (K:=P)).mp
  apply eq_bot_iff.mpr
  intro z hz
  change z = 0
  by_contra e
  obtain ⟨x,m,p,q⟩ := joint_kernel F.X_anti Pᗮ st z hz e Finset.univ
  have l := F.line size x (fun i => q i (Finset.mem_univ _))
  have r := (mem_orthogonal' _ _).mp m _ hy
  rw [l,inner_smul_left,mul_eq_zero] at r
  have b := (map_eq_zero _).mp (r.resolve_right ne)
  exact p (by rw [l,b,zero_smul])

theorem Frame.extend_onto (s : H) (ne : ⟪F.Ω,s⟫_ℂ ≠ 0) :
    Function.Surjective (F.extend size F.Y s) := by
  rw [←LinearMap.range_eq_top]
  refine F.cyclic size _ ?_ (y:=s) ?_ ne
  · rintro i _ ⟨v,rfl⟩
    exact ⟨F.Y i v,F.extend_letter size _ F.anti s i v⟩
  · exact ⟨F.Ω,F.extend_word size _ F.anti s []⟩

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Frame.X_anti
#print axioms XuGap.MagneticGrid.Centered.joint_kernel
#print axioms XuGap.MagneticGrid.Centered.Frame.line
#print axioms XuGap.MagneticGrid.Centered.Frame.cyclic
#print axioms XuGap.MagneticGrid.Centered.Frame.extend_onto

/-!
# The particle and hole frame in the supplied uncorrected band
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Submodule Filter Topology MeasureTheory
variable {n m k r K : ℕ} [NeZero n] {U : Config n} {B : ℝ} {s : Selection}
variable {d : Band U B} {Z : Reading d m} {u v : Fields n}
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000

abbrev sectorSlots (_Z : Reading d m) := Fin m ⊕ Fin (finrank ℂ (occupied d.H)ᗮ)

def emptyMode (d : Band U B) (i : Fin (finrank ℂ (occupied d.H)ᗮ)) : Fields n :=
  (stdOrthonormalBasis ℂ (occupied d.H)ᗮ i : (occupied d.H)ᗮ)

theorem mode_orth (d : Band U B) (i j : Fin (finrank ℂ (occupied d.H)ᗮ)) :
    ⟪emptyMode d i,emptyMode d j⟫_ℂ = if i=j then 1 else 0 :=
  orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ (occupied d.H)ᗮ).orthonormal i j

theorem mode_cross (Z : Reading d m) (i : Fin m) (j) :
    ⟪Z.L (Pi.single i 1),emptyMode d j⟫_ℂ = 0 :=
  (mem_orthogonal _ _).mp (stdOrthonormalBasis ℂ (occupied d.H)ᗮ j).property _ (left_member Z i)

def direction (Z : Reading d m) : sectorSlots Z → Source n
  | .inl i => (false,Z.L (Pi.single i 1))
  | .inr j => (true,emptyMode d j)

def createMode (Z : Reading d m) : sectorSlots Z → State n →ₗ[ℂ] State n
  | .inl i => eraseField (Z.L (Pi.single i 1))
  | .inr j => insertField (emptyMode d j)

def destroyMode (Z : Reading d m) : sectorSlots Z → State n →ₗ[ℂ] State n
  | .inl i => insertField (Z.L (Pi.single i 1))
  | .inr j => eraseField (emptyMode d j)

theorem mode_letter (Z : Reading d m) (i : sectorSlots Z) :
    initialLetter d (direction Z i) = createMode Z i := by
  cases i with
  | inl i => simp [initialLetter,direction,hole,fixed_left,createMode]
  | inr j =>
    have a : emptyMode d j ∈ (occupied d.H)ᗮ :=
      (stdOrthonormalBasis ℂ (occupied d.H)ᗮ j).property
    have b : onFields d.H (emptyMode d j) = 0 := by
      rw [←onFields_projection _ d.hH d.hh]
      change ((occupied d.H).orthogonalProjection (emptyMode d j) : Fields n) = 0
      rw [orthogonalProjection_eq_zero_iff.mpr a]
      rfl
    simp [initialLetter,direction,particle,b,createMode]

theorem mode_kills (Z : Reading d m) (i : sectorSlots Z) :
    destroyMode Z i (input Z) = 0 := by
  cases i with
  | inl i => exact filled_duplicate _ _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  | inr j =>
    apply filled_erase
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact inner_eq_zero_symm.mp (mode_cross Z i j)

theorem mode_adj (Z : Reading d m) (i : sectorSlots Z) (x y : State n) :
    ⟪createMode Z i x,y⟫_ℂ = ⟪x,destroyMode Z i y⟫_ℂ := by
  cases i with
  | inl i => exact erase_adjoint _ _ _
  | inr j => exact insert_adjoint _ _ _

theorem mode_anti (Z : Reading d m) : exterior (createMode Z) := by
  rintro (i|i) (j|j) x <;> simp only [createMode]
  · exact erase_car _ _ _
  · rw [field_car,mode_cross,zero_smul]
  · rw [add_comm,field_car,mode_cross,zero_smul]
  exact insert_car _ _ _

theorem mode_mixed (o : Ordered Z) (i j : sectorSlots Z) (x : State n) :
    destroyMode Z i (createMode Z j x) + createMode Z j (destroyMode Z i x) =
      if i = j then x else 0 := by
  rcases i with i|i <;> rcases j with j|j <;> simp only [destroyMode,createMode,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq,ite_false]
  · rw [add_comm,field_car,left_orth o]
    by_cases h : i = j
    · simp [h]
    simp [h,Ne.symm h]
  · exact insert_car _ _ _
  · exact erase_car _ _ _
  rw [field_car,mode_orth]
  split <;> simp

def polarized (o : Ordered Z) : Frame (sectorSlots Z) (State n) :=
  ⟨input Z, destroyMode Z, createMode Z, input_unit o, mode_kills Z, mode_adj Z,
    mode_anti Z, mode_mixed o⟩

theorem polar_size (Z : Reading d m) : finrank ℂ (State n) = 2^Fintype.card (sectorSlots Z) := by
  have e := Z.L.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr Z.inj,finrank_bot,add_zero,Z.source] at e
  have a : finrank ℂ (occupied d.H) = m := by simpa using e
  rw [physical_size,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,←a,
    finrank_add_finrank_orthogonal,(flatten n).finrank_eq]
  simp

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.mode_orth
#print axioms XuGap.MagneticGrid.Centered.mode_cross
#print axioms XuGap.MagneticGrid.Centered.mode_letter
#print axioms XuGap.MagneticGrid.Centered.mode_kills
#print axioms XuGap.MagneticGrid.Centered.mode_adj
#print axioms XuGap.MagneticGrid.Centered.mode_anti
#print axioms XuGap.MagneticGrid.Centered.mode_mixed
#print axioms XuGap.MagneticGrid.Centered.polar_size

/-!
# Finite graph coordinates obtained from all the actual terminal degrees
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Submodule Filter Topology MeasureTheory
variable {n m k r K : ℕ} [NeZero n] {U : Config n} {B : ℝ} {s : Selection}
variable {d : Band U B} {Z : Reading d m} {u v : Fields n}
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000

variable (o : Ordered Z) (p : PairedRead d.F u v) (l : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0)

def liftOperator (o : Ordered Z) (u v : Fields n) :=
  (polarized o).extend (polar_size Z) (createMode Z) (oriented Z u v)

include p l ne in
theorem lift_onto : Function.Surjective (liftOperator o u v) :=
  (polarized o).extend_onto (polar_size Z) _ (input_nonzero o p l ne)

include p l ne in
theorem lift_bijective : Function.Bijective (liftOperator o u v) :=
  ⟨LinearMap.injective_iff_surjective.mpr (lift_onto o p l ne),lift_onto o p l ne⟩

def undo (o : Ordered Z) (p : PairedRead d.F u v) (l : m+4 = 6*n^4) (ne : Z.D.det ≠ 0) :=
  (LinearEquiv.ofBijective (liftOperator o u v) (lift_bijective o p l ne)).symm

theorem lift_undo (x : State n) :
    liftOperator o u v (undo o p l ne x) = x :=
  (LinearEquiv.ofBijective _ (lift_bijective o p l ne)).apply_symm_apply x

theorem native_mode (Z : Reading d m) (x : State n) (w : List (sectorSlots Z)) :
    letters (initialLetter d) (w.map (direction Z)) x = ket (createMode Z) x w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.map_cons,letter_action,mode_letter,ih,ket]

def modeWords (Z : Reading d m) (x : State n) : WordSum n :=
  (Finset.univ : Finset (Finset (sectorSlots Z))).toList.map fun s =>
    (⟪ket (createMode Z) (input Z) s.toList,x⟫_ℂ,s.toList.map (direction Z))

theorem lift_action (u v : Fields n) (x : State n) :
    plainAction (initialLetter d) (modeWords Z x) (oriented Z u v) =
      liftOperator o u v x := by
  have t := congrArg (liftOperator o u v) ((polarized o).resolution (polar_size Z) x)
  rw [map_sum] at t
  simp only [map_smul,liftOperator,Frame.extend_word _ _ _ (mode_anti Z)] at t
  rw [plainAction,modeWords,List.map_map,Finset.sum_map_toList]
  simp only [Function.comp_apply,native_mode]
  exact t

def decoded (o : Ordered Z) (p : PairedRead d.F u v) (l : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0) (x : State n) :=
  modeWords Z (undo o p l ne x)

theorem decode (x : State n) :
    plainAction (initialLetter d) (decoded o p l ne x) (oriented Z u v) = x := by
  rw [decoded,lift_action o,lift_undo]

theorem decoded_read (x : State n) :
    wordRead Z (fourColumns u v) (decoded o p l ne x) = ⟪plusKet n,x⟫_ℂ := by
  rw [oriented_sum o p l ne,decode]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.lift_onto
#print axioms XuGap.MagneticGrid.Centered.lift_bijective
#print axioms XuGap.MagneticGrid.Centered.lift_undo
#print axioms XuGap.MagneticGrid.Centered.native_mode
#print axioms XuGap.MagneticGrid.Centered.lift_action
#print axioms XuGap.MagneticGrid.Centered.decode
#print axioms XuGap.MagneticGrid.Centered.decoded_read
