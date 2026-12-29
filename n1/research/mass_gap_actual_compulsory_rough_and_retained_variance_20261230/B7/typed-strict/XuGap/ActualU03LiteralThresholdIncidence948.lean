import XuGap.ActualU03TypedSeedRoster948
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The exact original ActualU2Flags.faceChord / faceFlags and
ActualU2SiteFlags.siteFlags formula, with the proven originalSite
coordinate map retained. At intact nonzero default choices every
above-threshold face is necessarily selected nondefault. -/
namespace XuGap.ActualU03LiteralThresholdIncidence948
open scoped Matrix.L2OpNorm BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (Config Mat2 plaquette fundamental)
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualNativeRepairBadFacePrice948
open XuGap.ActualU03TypedSeedRoster948
variable {n:ℕ} [NeZero n]
noncomputable section

def actualFaceChord (U:Config n)(p:FlagFace n):ℝ:=
  ‖(1:Mat2)-plaquette U p.1 p.2.val.1 p.2.val.2‖

def actualAboveThreshold (t:ℝ)(U:Config n):Finset (FlagFace n):=
  Finset.univ.filter (fun p=>t<actualFaceChord U p)

def actualFlagSites (t:ℝ)(U:Config n):Finset (Site n):=
  (actualAboveThreshold t U).biUnion flagVertices

theorem actual_face_chord_le_two (U:Config n)(p:FlagFace n):actualFaceChord U p≤2:=by
  have hU (u:XuGap.ActualFiniteSU2OverlapU01.SU2):fundamental u∈unitary Mat2:=u.val.property
  have hp:plaquette U p.1 p.2.val.1 p.2.val.2∈unitary Mat2:=by
    unfold plaquette
    exact mul_mem (mul_mem (mul_mem (hU _) (hU _)) (unitary.star_mem (hU _))) (unitary.star_mem (hU _))
  unfold actualFaceChord
  calc
    _≤‖(1:Mat2)‖+‖plaquette U p.1 p.2.val.1 p.2.val.2‖:=norm_sub_le _ _
    _=2:=by rw [CStarRing.norm_one,CStarRing.norm_of_mem_unitary hp]; norm_num

-- Literal (10.10) default factor; its smooth profile is zero at
-- squared normalized chord ≥ 4. The nondefault factor is 1−this.
def actualFineDefault (χ:ℝ→ℝ)(t δ:ℝ)(U:Config n)(p:FlagFace n):ℝ:=
  χ ((actualFaceChord U p/(δ*t))^2)

theorem actual_nonzero_default_chord (χ:ℝ→ℝ)(t δ:ℝ)(U:Config n)(p:FlagFace n)
    (ht:0<t)(hδ:0<δ)(hχ:∀ x≥4,χ x=0)
    (hn:actualFineDefault χ t δ U p≠0):actualFaceChord U p≤2*δ*t:=by
  by_contra h
  push_neg at h
  have hd:0<δ*t:=mul_pos hδ ht
  have hdiv:2<actualFaceChord U p/(δ*t):=(lt_div_iff₀ hd).mpr (by linarith)
  have hs:4≤(actualFaceChord U p/(δ*t))^2:=by nlinarith
  exact hn (hχ _ hs)

theorem actual_threshold_subset_nondeft (t δ:ℝ)(U:Config n)(Sf:Finset (FlagFace n))
    (hsmall:2*δ*t<t)
    (hdefault:∀ p∉Sf,actualFaceChord U p≤2*δ*t):
    actualAboveThreshold t U⊆Sf:=by
  intro p hp
  have h:= (Finset.mem_filter.mp hp).2
  by_contra hn
  exact (not_lt_of_ge ((hdefault p hn).trans (le_of_lt hsmall))) h

theorem actual_flag_incident_nondeft (t δ:ℝ)(U:Config n)(Sf:Finset (FlagFace n))
    (hsmall:2*δ*t<t)(hdefault:∀ p∉Sf,actualFaceChord U p≤2*δ*t)
    (x:Site n)(hx:x∈actualFlagSites t U):∃ p∈Sf,x∈flagVertices p:=by
  classical
  obtain ⟨p,hp,hx⟩:=Finset.mem_biUnion.mp hx
  exact ⟨p,actual_threshold_subset_nondeft t δ U Sf hsmall hdefault hp,hx⟩

-- At intact nonzero actual fine partition every default factor is
-- nonzero. Deleted defaults later need not obey this implication.
def actualFineSector (χ:ℝ→ℝ)(t δ:ℝ)(U:Config n)(Sf:Finset (FlagFace n)):ℝ:=
  ∏ p:FlagFace n, if p∈Sf then 1-actualFineDefault χ t δ U p else actualFineDefault χ t δ U p

theorem actual_intact_sector_incidence (χ:ℝ→ℝ)(t δ:ℝ)(U:Config n)(Sf:Finset (FlagFace n))
    (ht:0<t)(hδ:0<δ)(hδ' : δ<1/2)(hχ:∀ x≥4,χ x=0)
    (hn:actualFineSector χ t δ U Sf≠0)(x:Site n)(hx:x∈actualFlagSites t U):
    ∃ p∈Sf,x∈flagVertices p:=by
  classical
  have hs:2*δ*t<t:=by nlinarith
  apply actual_flag_incident_nondeft t δ U Sf hs _ x hx
  intro p hp
  apply actual_nonzero_default_chord χ t δ U p ht hδ hχ
  unfold actualFineSector at hn
  have hn' := (Finset.prod_ne_zero_iff.mp hn) p (Finset.mem_univ _)
  simpa [hp] using hn'


end
end XuGap.ActualU03LiteralThresholdIncidence948
#print axioms XuGap.ActualU03LiteralThresholdIncidence948.actual_face_chord_le_two
#print axioms XuGap.ActualU03LiteralThresholdIncidence948.actual_nonzero_default_chord
#print axioms XuGap.ActualU03LiteralThresholdIncidence948.actual_threshold_subset_nondeft
#print axioms XuGap.ActualU03LiteralThresholdIncidence948.actual_flag_incident_nondeft
#print axioms XuGap.ActualU03LiteralThresholdIncidence948.actual_intact_sector_incidence
