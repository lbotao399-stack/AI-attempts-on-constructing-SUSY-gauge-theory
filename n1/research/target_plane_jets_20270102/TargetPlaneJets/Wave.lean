import TargetPlaneJets.Frequency

/-! A box plane wave and its exact increment. The secant remains a Schwartz test when a coordinate or the entire phase is zero. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open TargetGradedClusters
variable {d r : ℕ}
variable (χ : Test d) (hc : HasCompactSupport ⇑χ)
  {b : Fin r → Chart d → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i))
theorem section_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P → Chart d → ℂ} (h : ContDiff ℝ ∞ (Function.uncurry g)) (u : P) :
    ContDiff ℝ ∞ (g u) :=
  h.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun x : Chart d => (u,x)))

include hb in
theorem wave_regular (l : List (Fin r)) :
    ContDiff ℝ ∞ (fun z : Chart r × Chart d => amplitude b z.1 l z.2) :=
  amplitude_smooth (b:=fun _ => b) (fun i => (hb i).comp contDiff_snd) contDiff_id l

include hb in
theorem wave_section (l : List (Fin r)) (p : Chart r) :
    ContDiff ℝ ∞ (amplitude b p l) :=
  section_smooth (g:=fun u => amplitude b u l) (wave_regular hb l) p

def wave (l : List (Fin r)) (p : Chart r) : Test d :=
  dress χ hc _ (wave_section hb l p)

def sec (b : Fin r → Chart d → ℝ) (l : List (Fin r)) (i : Fin r) (p h : Chart r)
    (x : Chart d) : ℂ :=
  amplitude b p (i::l) x * expQuot (exponent b h x)

include hb in
theorem sec_regular (l : List (Fin r)) (i : Fin r) (p : Chart r) :
    ContDiff ℝ ∞ (Function.uncurry (sec b l i p)) :=
  ((wave_section hb (i::l) p).comp contDiff_snd).mul
    (quotient_smooth.comp (exponent_smooth (b:=fun _ => b)
      (fun j => (hb j).comp contDiff_snd) contDiff_id))

def piece (l : List (Fin r)) (i : Fin r) (p h : Chart r) : Test d :=
  dress χ hc _ (section_smooth (g:=sec b l i p) (sec_regular hb l i p) h)

theorem at_zero (l : List (Fin r)) (i : Fin r) (p : Chart r) :
    piece χ hc hb l i p 0 = wave χ hc hb (i::l) p := by
  ext x
  simp [piece,wave,dress_apply,sec,exponent,quotient_zero]

theorem piece_cont (l : List (Fin r)) (i : Fin r) (p : Chart r) :
    Continuous (piece χ hc hb l i p) :=
  dress_continuous χ hc _ _ (sec_regular hb l i p)

end
end TargetPlaneJets

#print axioms TargetPlaneJets.section_smooth
#print axioms TargetPlaneJets.wave_regular
#print axioms TargetPlaneJets.wave_section
#print axioms TargetPlaneJets.wave
#print axioms TargetPlaneJets.sec
#print axioms TargetPlaneJets.sec_regular
#print axioms TargetPlaneJets.piece
#print axioms TargetPlaneJets.at_zero
#print axioms TargetPlaneJets.piece_cont
