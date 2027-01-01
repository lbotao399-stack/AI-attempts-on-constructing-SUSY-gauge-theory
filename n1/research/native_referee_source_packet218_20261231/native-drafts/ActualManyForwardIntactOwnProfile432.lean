import ActualManyForwardStrengthReadDisjoint432
import ActualManyForwardStrengthScore432
import ActualFirstHardTwoOwnerInput432
import OriginalActualChosenSeedSector851

/-! Original (10.10) intact own-face factor for direct physical
forward strengths. A mark reads exactly one physical fine face. Keep
its original default profile in the selected mark (or in its existing
mandatory B product), once, before expanding other optional factors.
Every nondefault marked face is a distinct actual Sf seed if MID
roots are distinct. This value bound does not require the affine
mean copy (nor a new rare event, nor a changed law). Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open Paper XuGap.ActualChosenSeedSector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators

variable (N:ℕ+)

def actualForwardOwnFace (m:ActualMixedStrengthMark N):
    Paper.Lattice (N*2)×Fin 4×Fin 4 :=
  (Paper.fineSite m.x,min m.μ m.ν,max m.μ m.ν)

def actualForwardOwnChord (U:Paper.GaugeField (N*2))(m:ActualMixedStrengthMark N):ℝ :=
  chord (sourceLink (Paper.plaquette U (Paper.fineSite m.x) (min m.μ m.ν) (max m.μ m.ν)))

theorem actualOwnFace_eq_root (m n:ActualMixedStrengthMark N)
    (h:actualForwardOwnFace N m=actualForwardOwnFace N n):m.x=n.x:=by
  have hh:=congrArg (fun q:Paper.Lattice (N*2)×Fin 4×Fin 4=>hardMidParent N q.1) h
  simpa [actualForwardOwnFace,hardMidParent_fineSite] using hh

/-- Canonical positive plane: reversing the two physical directions
takes the inverse loop at exactly the same basepoint, preserving
the compact chord (no second independently selected seed). -/
theorem actualForwardSwapPlaquette (U:Paper.GaugeField (N*2))
    (x:Paper.Lattice (N*2))(i j:Fin 4):
    Paper.plaquette U x j i=(Paper.plaquette U x i j)⁻¹:=by
  simp [Paper.plaquette,mul_inv_rev]

theorem actualOwnerInverseChord (q:XuGap.ActualFiniteSU2OverlapU01.SU2):
    chord q⁻¹=chord q:=by
  unfold chord
  simp [traceReal_eq,fund_inv,Matrix.star_apply,Complex.conj_re]

theorem actualForwardOwnChord_raw (U:Paper.GaugeField (N*2))(m:ActualMixedStrengthMark N):
    actualForwardOwnChord N U m=
      chord (sourceLink (Paper.plaquette U (Paper.fineSite m.x) m.μ m.ν)):=by
  unfold actualForwardOwnChord
  rcases le_total m.μ m.ν with h|h
  · simp [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,actualForwardSwapPlaquette]
    change chord (HeldHaar.ownerSourceMulEquiv
      (Paper.plaquette U (Paper.fineSite m.x) m.μ m.ν)⁻¹)=_
    rw [map_inv,actualOwnerInverseChord]

theorem actualForwardDegenerateZero (U:Paper.GaugeField (N*2))(m:ActualMixedStrengthMark N)
    (h:m.μ=m.ν):Paper.fieldStrength U m.x m.μ m.ν m.a=0:=by
  unfold Paper.fieldStrength
  rw [h]
  have hp:Paper.plaquette U (Paper.fineSite m.x) m.ν m.ν=1:=by simp [Paper.plaquette]
  rw [hp]
  fin_cases m.a <;> simp [Paper.pauli,Matrix.trace,Fin.sum_univ_two]

theorem actualForwardStrengthChordCap (U:Paper.GaugeField (N*2))(m:ActualMixedStrengthMark N):
    ‖Paper.fieldStrength U m.x m.μ m.ν m.a‖≤actualForwardOwnChord N U m:=by
  rw [actualAuthorStrengthColor N U m,Complex.norm_real,Real.norm_eq_abs]
  rw [actualForwardOwnChord_raw]
  let P:=sourceLink (Paper.plaquette U (Paper.fineSite m.x) m.μ m.ν)
  have h:=Finset.single_le_sum (f:=fun a:Fin 3=>(curvature P a)^2)
    (fun _ _=>sq_nonneg _) (Finset.mem_univ m.a)
  exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    (by rw [sq_abs]; exact h.trans (curvature_chord_le P))

/-- Small profile on this exact physical face, not a derived
condition involving a possibly different copied or MID plaquette. -/
theorem actualOwnDefaultStrengthPrice
    (U:Paper.GaugeField (N*2))(m:ActualMixedStrengthMark N)
    (χ:ℝ→ℝ)(δ t:ℝ)(hδ:0<δ)(ht:0<t)
    (hχ:∀ z,4≤z→χ z=0)
    (hlive:smallProfile χ (δ*t) (actualForwardOwnChord N U m)≠0):
    ‖Paper.fieldStrength U m.x m.μ m.ν m.a/(t:ℂ)‖≤2*δ:=by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  apply (div_le_iff₀ ht).mpr
  exact (actualForwardStrengthChordCap N U m).trans
    (actualSmallProfileUpper _ _ _ (mul_pos hδ ht) hχ hlive |>.trans_eq (by ring))

variable {JMark:Type}[Fintype JMark][DecidableEq JMark]
variable (mark:JMark→ActualMixedStrengthMark N)
variable (Sf:Finset (Paper.Lattice (N*2)×Fin 4×Fin 4))

def actualMarkedOwnSeedCount:ℕ :=
  (Finset.univ.filter fun j:JMark=>actualForwardOwnFace N (mark j)∈Sf).card

theorem actualMarkedOwnSeedCount_le
    (hRoots:Function.Injective (fun j:JMark=>(mark j).x)):
    actualMarkedOwnSeedCount N mark Sf≤Sf.card:=by
  classical
  let H:=Finset.univ.filter fun j:JMark=>actualForwardOwnFace N (mark j)∈Sf
  let f:JMark↪(Paper.Lattice (N*2)×Fin 4×Fin 4):=
    ⟨fun j=>actualForwardOwnFace N (mark j),fun _ _ h=>hRoots (actualOwnFace_eq_root N _ _ h)⟩
  have hs:H.map f⊆Sf:=by
    intro p hp
    rcases Finset.mem_map.mp hp with ⟨j,hj,rfl⟩
    exact (Finset.mem_filter.mp hj).2
  simpa [actualMarkedOwnSeedCount,H] using Finset.card_le_card hs

/-- Same mark product on an intact/live selected profile branch.
The cost t^-1 is only for marked fine faces actually in Sf. -/
theorem actualManyForwardIntactOwnPrice
    (U:Paper.GaugeField (N*2))(χ:ℝ→ℝ)(δ t:ℝ)
    (hδ:0<δ)(hδsmall:2*δ≤1)(ht:0<t)
    (hχ:∀ z,4≤z→χ z=0)
    (hLive:∀j:JMark,(mark j).μ≠(mark j).ν→actualForwardOwnFace N (mark j)∉Sf→
      smallProfile χ (δ*t) (actualForwardOwnChord N U (mark j))≠0):
    ‖actualManyPhysicalStrengthScalar N mark t U‖≤
      (t⁻¹)^(actualMarkedOwnSeedCount N mark Sf):=by
  classical
  unfold actualManyPhysicalStrengthScalar
  rw [norm_prod]
  calc
    _≤∏j:JMark,if actualForwardOwnFace N (mark j)∈Sf then t⁻¹ else 1:=by
      apply Finset.prod_le_prod (fun _ _=>norm_nonneg _)
      intro j _
      split
      · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
        exact (div_le_div_of_nonneg_right (actualAuthorStrengthHardCap N U (mark j)) ht.le).trans_eq (one_div t)
      · rename_i hj
        by_cases hdeg:(mark j).μ=(mark j).ν
        · simp [actualForwardDegenerateZero N U (mark j) hdeg]
        · exact (actualOwnDefaultStrengthPrice N U (mark j) χ δ t hδ ht hχ (hLive j hdeg hj)).trans hδsmall
    _=_:=by
      rw [Finset.prod_ite]
      simp [actualMarkedOwnSeedCount,Finset.prod_const]

/-- Keep a fixed fraction of the existing physical typed seed
energy after paying every distinct hard direct forward strength.
No fresh representative or repeated seed probability is spent. -/
theorem actualMarkedOwnSeedReserve
    {B Flag:Type}[DecidableEq B][DecidableEq Flag]
    (Sn:Finset B)(Bad:Finset Flag)
    (t c S:ℝ)(ht:0<t)(ht1:t≤1)(hc:0≤c)
    (hDelay:Real.log t⁻¹≤c*S^2/2)
    (hRoots:Function.Injective (fun j:JMark=>(mark j).x)):
    Real.exp (-c*S^2*((actualChosenSeeds Sf Sn Bad).card:ℝ))*
      (t⁻¹)^(actualMarkedOwnSeedCount N mark Sf)≤
    Real.exp (-(c*S^2/2)*((actualChosenSeeds Sf Sn Bad).card:ℝ)):=by
  classical
  have hcard:=actualMarkedOwnSeedCount_le N mark Sf hRoots
  have hAll:actualMarkedOwnSeedCount N mark Sf≤(actualChosenSeeds Sf Sn Bad).card:=by
    rw [actualChosenSeedCard]
    omega
  have hCast:((actualMarkedOwnSeedCount N mark Sf):ℝ)≤
      ((actualChosenSeeds Sf Sn Bad).card:ℝ):=by exact_mod_cast hAll
  have hi:0<t⁻¹:=inv_pos.mpr ht
  have hlog:0≤Real.log t⁻¹:=Real.log_nonneg ((one_le_inv₀ ht).mpr ht1)
  have hcap:((actualMarkedOwnSeedCount N mark Sf):ℝ)*Real.log t⁻¹≤
      ((actualChosenSeeds Sf Sn Bad).card:ℝ)*(c*S^2/2):=
    (mul_le_mul_of_nonneg_right hCast hlog).trans
      (mul_le_mul_of_nonneg_left hDelay (Nat.cast_nonneg _))
  calc
    _=Real.exp (-c*S^2*((actualChosenSeeds Sf Sn Bad).card:ℝ)+
          ((actualMarkedOwnSeedCount N mark Sf):ℝ)*Real.log t⁻¹):=by
      rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log hi]
    _≤_:=Real.exp_le_exp.mpr (by linarith only [hcap])

/-- Exact local regroup before optional expansion. A default own-face
factor outside B is carried by the distinguished physical marker as
one factor, rather than selected independently. Inside B it remains
there, and this identity merely moves parentheses without duplication. -/
theorem actualOwnProfileRegroup
    (χ:ℝ→ℝ)(δ t:ℝ)(U:Paper.GaugeField (N*2))(m:ActualMixedStrengthMark N)(other:ℂ):
    (Paper.fieldStrength U m.x m.μ m.ν m.a/(t:ℂ))*
        (1+((smallProfile χ (δ*t) (actualForwardOwnChord N U m):ℝ):ℂ)-1)*other=
      ((Paper.fieldStrength U m.x m.μ m.ν m.a/(t:ℂ))*
        ((smallProfile χ (δ*t) (actualForwardOwnChord N U m):ℝ):ℂ))*other:=by ring

end Step17Source.Occupied.HardTwo
