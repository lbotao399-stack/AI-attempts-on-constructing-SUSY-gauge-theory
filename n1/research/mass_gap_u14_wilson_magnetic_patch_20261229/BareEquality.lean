import WilsonPatch.FullSea
import WilsonBand

/-!
# Exact bare ordered pair in the normalized four-mode reader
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

variable {u v : Fields n}

theorem particle_fixed (c : d.C₀ = 0) (hu : u ∈ missing d.F) : particle d u = u := by
  have e : d.F = d.H := by
    rw [Band.F,c]
    exact empty_graph d.H d.hH d.hh
  have z := ((missing_iff d.F (band_graph d).1 u).mp hu).1
  rw [e] at z
  rw [particle,z,sub_zero]

theorem exact_pair (o : Ordered Z) (c : d.C₀ = 0) (T : BandSlope d)
    (hu : u ∈ missing d.F) (hv : v ∈ missing d.F)
    (f g : Site n → ℝ) :
    markedPair Z f g u (gridJ physicalJ u) v (gridJ physicalJ v) =
      Z.D.det * slotPair f g (asSite u) (asSite (gridJ physicalJ u))
        (asSite v) (asSite (gridJ physicalJ v)) := by
  have a := graph_partner d hu
  have b := graph_partner d hv
  rw [pair_factor o T hu a hv b,particle_fixed c hu,particle_fixed c a,
    particle_fixed c hv,particle_fixed c b,creation_exact f g hu.2 hv.2]

theorem signed_slot (o : Ordered Z) (c : d.C₀ = 0) (T : BandSlope d)
    (sz : m + 4 = 6*n^4) (hz : Z.D.det ≠ 0)
    (hu : u ∈ missing d.F) (hv : v ∈ missing d.F)
    (nu : ‖u‖ = 1) (nv : ‖v‖ = 1)
    (p : ⟪v,u⟫_ℂ = 0) (q : ⟪v,gridJ physicalJ u⟫_ℂ = 0)
    (a : Roster (physicalPlus n) k) {l : ℕ} (y : Roster (occupied d.H) l)
    {f g : Site n → ℝ} (pf : ∀ x, 0 ≤ f x) (pg : ∀ x, 0 ≤ g x)
    {b : ℝ} (pb : 0 ≤ b) (eq : slotPair f g (asSite u) (asSite (gridJ physicalJ u))
      (asSite v) (asSite (gridJ physicalJ v)) = (b:ℂ)) :
    (barePair a.ket y.ket f g 1).re = Z.D.det.re*b := by
  rw [←pair_norm_exact o c sz hz hu hv nu nv p q a y f g pf pg,
    exact_pair o c T hu hv,eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg pb]
  exact congrArg (fun t => t*b) (show ‖Z.D.det‖ = Z.D.det.re from by
    simpa using (congrArg Complex.re (reading_sign Z o)).symm)

theorem mass_factor (A : Config n) (K : ℕ) (r : ℝ) :
    doubleRead K r A = r^2 * doubleRead K 1 A := by
  simp only [doubleRead,barePair,Complex.ofReal_one,one_pow,one_mul,←Complex.ofReal_pow,
    Complex.re_ofReal_mul]

def determinantFloor (p : PatchChoice) (n : ℕ) := (p.c/(n:ℝ))^(6*n^4-4)

theorem det_pos (p : PatchChoice) (n : ℕ) [NeZero n] : 0 < determinantFloor p n :=
  pow_pos (div_pos p.hc (Nat.cast_pos.mpr (NeZero.pos n))) _

theorem bare_factorization (p : PatchChoice) (g : ready p.s B n (3^p.j))
    (q : A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4))
    (o : Ordered Z) (c : d.C₀ = 0) (space : occupied d.H = periodicSpace A) :
    ∃ b : ℝ, 1/32 ≤ b ∧ determinantFloor p n ≤ Z.D.det.re ∧
      ∀ r, doubleRead (3^p.j) r A = r^2*(Z.D.det.re*b) := by
  obtain ⟨pair,_,det⟩ := ordered_volume p.s g q p.hc p.small Z o
  have hpos := (det_pos p n).trans_le det
  have hz : Z.D.det ≠ 0 := fun h => by rw [h,Complex.zero_re] at hpos;exact lt_irrefl _ hpos
  obtain ⟨u,hu,v,hv,nu,nv,pu,pv,b,eq,bp,_⟩ := pair
  have sz : m + 4 = 6*n^4 := (congrArg (fun x => x+4) (reading_size d Z).symm).trans
    (native_pair p.s g d q).2.1
  obtain ⟨T⟩ := band_slope g d q
  obtain ⟨_,a,e⟩ := plus_choice n
  obtain ⟨l,y,w⟩ := fine_choice A
  have yy : ∃ y : Roster (occupied d.H) l, fineKet A = y.ket := by
    rw [space]
    exact ⟨y,w⟩
  obtain ⟨y',w'⟩ := yy
  refine ⟨b,bp,det,fun r => ?_⟩
  rw [mass_factor,doubleRead,e,w']
  exact congrArg (fun t => r^2*t) (signed_slot o c T sz hz hu hv nu nv pu pv a y'
    (fun _ => (profile_unit _).1) (fun _ => (profile_unit _).1)
    ((by norm_num : (0:ℝ) ≤ 1/32).trans bp) eq)

#print axioms XuGap.MagneticGrid.WilsonPatch.particle_fixed
#print axioms XuGap.MagneticGrid.WilsonPatch.exact_pair
#print axioms XuGap.MagneticGrid.WilsonPatch.signed_slot
#print axioms XuGap.MagneticGrid.WilsonPatch.mass_factor
#print axioms XuGap.MagneticGrid.WilsonPatch.determinantFloor
#print axioms XuGap.MagneticGrid.WilsonPatch.det_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.bare_factorization

end XuGap.MagneticGrid.WilsonPatch
