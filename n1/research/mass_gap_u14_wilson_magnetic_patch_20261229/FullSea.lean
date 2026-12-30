import WilsonPatch.FourFrame
import SourceLetter

/-!
# Removing the occupied projection in a bare creation word
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
open scoped ComplexConjugate
variable {n m k : ℕ}
variable [NeZero n] {A : Config n} {B : ℝ} {d : Band A B} {Z : Reading d m}

def fullSea (d : Band A B) (s : State n) : Prop :=
  ∀ x ∈ occupied d.H, insertField x s = 0

variable {s : State n}

theorem full_insert (h : fullSea d s) (v : Fields n) : fullSea d (insertField v s) := by
  intro x hx
  have a := insert_car x v s
  rw [h x hx,map_zero,add_zero] at a
  exact a

theorem full_particle (h : fullSea d s) (v : Fields n) :
    insertField (particle d v) s = insertField v s := by
  have a := insert_add (particle d v) (onFields d.H v) s
  rw [h _ (LinearMap.mem_range_self _ _),add_zero,particle,sub_add_cancel] at a
  exact a.symm

theorem four_raw (h : fullSea d s) (i j : RootColor n) :
    letters (initialLetter d)
      (fourLetters (fieldUnit i 0) (fieldUnit i 1) (fieldUnit j 0) (fieldUnit j 1)) s =
        plusPair i (plusPair j s) := by
  let u := fieldUnit j 1
  let v := fieldUnit j 0
  let w := fieldUnit i 1
  let x := fieldUnit i 0
  change insertField (particle d x) (insertField (particle d w)
    (insertField (particle d v) (insertField (particle d u) s))) =
    insertField x (insertField w (insertField v (insertField u s)))
  rw [full_particle h,full_particle (full_insert h u),
    full_particle (full_insert (full_insert h u) v),
    full_particle (full_insert (full_insert (full_insert h u) v) w)]

theorem pair_phase (a : Roster (physicalPlus n) k) {l : ℕ} (y : Roster (occupied d.H) l)
    {u v : Fields n} {z r : ℂ}
    (p : filled (fourColumns u v ++ columns Z.R) = z • a.ket)
    (q : filled (graphColumns Z) = r • y.ket) (f g : Site n → ℝ) :
    markedPair Z f g u (gridJ physicalJ u) v (gridJ physicalJ v) =
      (conj z * r) * barePair a.ket y.ket f g 1 := by
  have h : fullSea d y.ket := fun _ hx => roster_full y hx
  simp only [markedPair,barePair,Complex.ofReal_one,one_pow,one_mul,
    double_mass,markedEntry,←show fourColumns u v =
      [u,gridJ physicalJ u,v,gridJ physicalJ v] from rfl,p,q,
    map_smul,inner_smul_left,inner_smul_right,four_raw h,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem signed_norm {x : ℂ} (h : 0 ≤ x.re) (b : x.im = 0) : ‖x‖ = x.re := by
  have e : x = (x.re:ℂ) := Complex.ext rfl b
  calc
    ‖x‖ = ‖(x.re:ℂ)‖ := congrArg norm e
    _ = x.re := by rw [Complex.norm_real,Real.norm_of_nonneg h]

theorem pair_norm_exact (o : Ordered Z) (c : d.C₀ = 0)
    (sz : m + 4 = 6*n^4) (hz : Z.D.det ≠ 0)
    {u v : Fields n} (hu : u ∈ missing d.F) (hv : v ∈ missing d.F)
    (nu : ‖u‖ = 1) (nv : ‖v‖ = 1)
    (p : ⟪v,u⟫_ℂ = 0) (q : ⟪v,gridJ physicalJ u⟫_ℂ = 0)
    (a : Roster (physicalPlus n) k) {l : ℕ} (y : Roster (occupied d.H) l)
    (f g : Site n → ℝ) (pf : ∀ x, 0 ≤ f x) (pg : ∀ x, 0 ≤ g x) :
    ‖markedPair Z f g u (gridJ physicalJ u) v (gridJ physicalJ v)‖ =
      (barePair a.ket y.ket f g 1).re := by
  obtain ⟨z,hz',ez⟩ := target_phase o a (fourColumns u v) sz
    (fun w hw => (four_in hu hv w hw).2) (target_unit o hz hu hv nu nv p q)
  obtain ⟨r,hr,er⟩ := source_phase o c y
  obtain ⟨b,im⟩ := bare_positive a y pf pg 1
  rw [pair_phase a y ez er,norm_mul,norm_mul,RCLike.norm_conj,hz',hr,
    one_mul,one_mul,signed_norm b im]

theorem empty_norm_exact (o : Ordered Z) (c : d.C₀ = 0) (g : VacuumFloor d)
    (a : Roster (physicalPlus n) k) {l : ℕ} (y : Roster (occupied d.H) l) :
    ‖Z.D.det‖ = (⟪a.ket,y.ket⟫_ℂ).re := by
  obtain ⟨sz,_,_⟩ := flat_ordered g o
  obtain ⟨z,hz,ez⟩ := target_phase o a [] sz (by simp) (right_filled o)
  obtain ⟨r,hr,er⟩ := source_phase o c y
  obtain ⟨b,_,im⟩ := vacuum_sign a y
  rw [←flat_empty g o,markedEntry,ez,er,letters,LinearMap.id_apply,
    inner_smul_left,inner_smul_right,norm_mul,norm_mul,RCLike.norm_conj,
    hz,hr,one_mul,one_mul,signed_norm b im]

#print axioms XuGap.MagneticGrid.WilsonPatch.fullSea
#print axioms XuGap.MagneticGrid.WilsonPatch.full_insert
#print axioms XuGap.MagneticGrid.WilsonPatch.full_particle
#print axioms XuGap.MagneticGrid.WilsonPatch.four_raw
#print axioms XuGap.MagneticGrid.WilsonPatch.pair_phase
#print axioms XuGap.MagneticGrid.WilsonPatch.signed_norm
#print axioms XuGap.MagneticGrid.WilsonPatch.pair_norm_exact
#print axioms XuGap.MagneticGrid.WilsonPatch.empty_norm_exact

end XuGap.MagneticGrid.WilsonPatch
