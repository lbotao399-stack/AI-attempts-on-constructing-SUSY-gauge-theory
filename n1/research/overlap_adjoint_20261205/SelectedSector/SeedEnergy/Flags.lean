import SeedEnergy.Owner

/-! Unpack a current physical output flag into its oriented plaquette and actual incident site, including periods that identify several corners. -/
namespace XuGap.SeedEnergy
noncomputable section
open scoped BigOperators

open SeedBudget NativeSchwartz ActualFiniteSU2OverlapU01
open ActualNativeFaceSelectorBall851 (nativeSupDist faceDist)
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (bad incident cell center)
open PatchGap (Plaquette)
open ActualNativeCurvatureChord851 (chord)
variable {l m : ℕ} [NeZero l] [NeZero m] {V U Q : Config m} {δ r t D W c : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)} {A₀ : Config (l*m)}
    {covered : Finset (Site (l*m))} {reg : Finset (Link (l*m))}
    {a : Link (l*m) → Fin 3 → ℝ}
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := torus m
open ActualInnerOwnerRefinement851 ActualOwnerEnergyBinding851
variable {o : ActualInnerComponent (sites l V δ fine block) r}
    {x : ActualNativeFaceSelectorBall851.Site m} (hr : 3 ≤ r)
    (sector : SeedJets.Intact l V δ r D W c t fine block covered reg A₀ U Q a)

def flags (p : Plaquette m) :=
  (incident p.1 p.2.1.1 p.2.1.2).image anchor

theorem four (p : Plaquette m) : (flags p).card ≤ 4 :=
  Finset.card_image_le.trans Finset.card_le_four

theorem edge (z : Site m) (i : Fin 4) : dist (anchor z) (anchor (advance z i)) ≤ 1 := by
  change (nativeSupDist _ _ : ℝ) ≤ 1
  exact_mod_cast PatchGap.one_step z i

theorem close (p : Plaquette m) (hy : x ∈ flags p) : dist (anchor p.1) x ≤ 2 := by
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
  simp only [incident,Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · simp
  · exact (edge _ _).trans (by norm_num)
  · exact (edge _ _).trans (by norm_num)
  exact (dist_triangle _ _ _).trans
    ((add_le_add (edge p.1 p.2.1.1) (edge _ p.2.1.2)).trans (by norm_num))

theorem flag (hx : x ∈ bad U t) : ∃ p : Plaquette m, t < TreeSlice.curvature U p ∧ x ∈ flags p := by
  classical
  obtain ⟨z,i,j,h,hp,hx⟩ := (Finset.mem_filter.mp hx).2
  exact ⟨(z,⟨(i,j),h⟩),hp,hx⟩

def name : Seeds l V δ fine block → Plaquette (l*m) ⊕ Link m ⊕ ActualNativeFaceSelectorBall851.Site m
  | .inl p => .inl p.val
  | .inr (.inl b) => .inr (.inl b.val)
  | .inr (.inr y) => .inr (.inr y.val)

theorem named : Function.Injective (name (l := l) (V := V) (δ := δ) (fine := fine)
    (block := block)) := by
  rintro (p|b|x) (q|d|y) h <;> simp [name] at h ⊢ <;> assumption

end
end XuGap.SeedEnergy
#print axioms XuGap.SeedEnergy.flags
#print axioms XuGap.SeedEnergy.four
#print axioms XuGap.SeedEnergy.edge
#print axioms XuGap.SeedEnergy.close
#print axioms XuGap.SeedEnergy.flag
#print axioms XuGap.SeedEnergy.name
#print axioms XuGap.SeedEnergy.named
