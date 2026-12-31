import Step05ActualFirstPaperTransportBandBorel432
import ActualOccupiedBareTranslatedCut432

/-! Numerical coefficient Borel of the EXACT compatible W or
independent repaired Vstar bare projection. H/T and full HS capped
T^k evaluated on that same physical MID field, original AP cut.
No uncut spectral equality or new matrix law assumed. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]{N:ℕ+}{Read:Type}
variable (U:Z→Paper.GaugeField N)
variable (hU:∀e:Paper.Lattice N×Fin 4,Measurable (fun z=>U z e))
variable (cut:Paper.Lattice N)

def actualFirstHeldFieldMatrixBorel432 (A:Z→Paper.FieldOp N):Prop:=
  ∀p q,Measurable (fun z=>A z p q)

theorem actualFirstHeldFieldMatrixMulBorel432 (A B:Z→Paper.FieldOp N)
    (hA:actualFirstHeldFieldMatrixBorel432 A)(hB:actualFirstHeldFieldMatrixBorel432 B):
    actualFirstHeldFieldMatrixBorel432 (fun z=>A z*B z):=by
  intro p q
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ (fun i _=>(hA p i).mul (hB i q))

theorem actualFirstHeldFieldMatrixPowBorel432 (A:Z→Paper.FieldOp N)
    (hA:actualFirstHeldFieldMatrixBorel432 A)(k:ℕ):
    actualFirstHeldFieldMatrixBorel432 (fun z=>(A z)^k):=by
  induction k with
  | zero=>intro p q;exact measurable_const
  | succ k ih=>simpa only [pow_succ] using actualFirstHeldFieldMatrixMulBorel432 _ A ih hA

theorem actualFirstBareHoppingBorel432 (i:Fin 4):
    actualFirstHeldFieldMatrixBorel432 (fun z=>Paper.hopping cut (U z) i):=by
  intro p q
  by_cases he:p.1+Paper.unitStep i=q.1
  · simpa only [Paper.hopping,Matrix.of_apply,if_pos he] using measurable_const.mul
      (measurable_const.mul (actualFirstPaperAdjointBorel432 _ (hU (p.1,i)) p.2.2 q.2.2))
  · simp [Paper.hopping,he]

theorem actualFirstBareWilsonHBorel432:
    actualFirstHeldFieldMatrixBorel432 (fun z=>actualBareCutH cut (U z)):=by
  have hHop:=actualFirstBareHoppingBorel432 U hU cut
  have hWilson:actualFirstHeldFieldMatrixBorel432 (fun z=>Paper.wilson cut (U z)):=by
    intro p q
    unfold Paper.wilson
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.mul_apply]
    apply measurable_const.add
    apply Finset.measurable_sum
    intro i _
    apply Measurable.add
    · exact measurable_const.sub ((measurable_const :Measurable (fun _ :Z=>(1/2:ℝ))).smul
        ((hHop i p q).add (continuous_star.measurable.comp (hHop i q p))))
    · apply Finset.measurable_sum
      intro v _
      exact measurable_const.mul ((measurable_const :Measurable (fun _ :Z=>(1/2:ℝ))).smul
        ((hHop i v q).sub (continuous_star.measurable.comp (hHop i q v))))
  exact actualFirstHeldFieldMatrixMulBorel432 (fun _=>Paper.onSpin Paper.gammaFive) _
    (fun _ _=>measurable_const) hWilson

theorem actualFirstBareSlackBorel432:
    actualFirstHeldFieldMatrixBorel432 (fun z=>actualBareCutSlack cut (U z)):=by
  intro p q
  exact measurable_const.sub ((measurable_const :Measurable (fun _ :Z=>(1/256:ℝ))).smul
    (actualFirstHeldFieldMatrixPowBorel432 _ (actualFirstBareWilsonHBorel432 U hU cut) 2 p q))

theorem actualFirstBareCapBorel432 (k:ℕ):
    actualFirstHeldFieldMatrixBorel432 (fun z=>actualBareCutCappedPower cut (U z) k):=by
  let A:=fun z=>(actualBareCutSlack cut (U z))^k
  have hA:=actualFirstHeldFieldMatrixPowBorel432 _ (actualFirstBareSlackBorel432 U hU cut) k
  intro p q
  have hS:Measurable (fun z=>actualSiteBlockHSsq (A z) p.1 q.1):=by
    unfold actualSiteBlockHSsq
    exact Finset.measurable_sum _ (fun a _=>Finset.measurable_sum _ (fun b _=>
      (hA (p.1,a.1,a.2) (q.1,b.1,b.2)).norm.pow_const 2))
  have hπ:Measurable actualBareBlockProfile:=(actualBareBlockProfile_smooth 0).continuous.measurable
  exact (Complex.measurable_ofReal.comp (hπ.comp (hS.div_const _))).mul (hA p q)

def actualFirstHeldBarePhysicalBlock432 (A:Z→Paper.FieldOp N)(z0:Z)(rad:ℕ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualFirstHeldCountableColorPath432 Z (SpinSite N) (SpinSite N) Read:=
  ⟨actualBarePhysicalBlockBank (A z0) rad readMap stride a,
    fun z=>(actualBarePhysicalBlockBank (A z) rad readMap stride a).coeff⟩

theorem actualFirstHeldBarePhysicalBlockAt432 (A:Z→Paper.FieldOp N)(z0:Z)(rad:ℕ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(z:Z):
    (actualFirstHeldBarePhysicalBlock432 A z0 rad readMap stride a).at z=
      actualBarePhysicalBlockBank (A z) rad readMap stride a:=rfl

theorem actualFirstHeldBarePhysicalBlockBorel432 (A:Z→Paper.FieldOp N)(z0:Z)(rad:ℕ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
    (hA:actualFirstHeldFieldMatrixBorel432 A):
    (actualFirstHeldBarePhysicalBlock432 A z0 rad readMap stride a).borel:=by
  intro x y p c d
  exact hA (x.1,x.2,c) (y.1,y.2,d)

def actualFirstHeldBareProjection432 (z0:Z)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualFirstHeldCountableColorPath432 Z (SpinSite N) (SpinSite N) Read:=
  let k:=actualBareSignBlockLength
  let H:=actualFirstHeldBarePhysicalBlock432 (fun z=>actualBareCutH cut (U z)) z0 1 readMap stride a
  let T:=actualFirstHeldBarePhysicalBlock432 (fun z=>actualBareCutSlack cut (U z)) z0 2 readMap stride a
  let D:=actualFirstHeldBarePhysicalBlock432 (fun z=>actualBareCutCappedPower cut (U z) k) z0 (2*k) readMap stride a
  let powers:=fun j:ℕ=>ActualFirstHeldCountableColorPath432.series
    (fun r=>(SignScalar.c (j*k+r):ℂ))
    (fun r=>if r<k then ActualFirstHeldCountableColorPath432.mul
      (ActualFirstHeldCountableColorPath432.pow D j) (ActualFirstHeldCountableColorPath432.pow T r)
      else ActualFirstHeldCountableColorPath432.const ActualCountableColorPath.zero)
  ActualFirstHeldCountableColorPath432.scale (1/2:ℂ)
    (ActualFirstHeldCountableColorPath432.add (ActualFirstHeldCountableColorPath432.const ActualCountableColorPath.one)
      (ActualFirstHeldCountableColorPath432.scale (1/16:ℂ)
        (ActualFirstHeldCountableColorPath432.mul H (ActualFirstHeldCountableColorPath432.series (fun _=>1) powers))))

theorem actualFirstHeldBareProjectionBorel432 (z0:Z)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    (actualFirstHeldBareProjection432 U cut z0 readMap stride a).borel:=by
  unfold actualFirstHeldBareProjection432
  apply ActualFirstHeldCountableColorPath432.scale_borel
  apply ActualFirstHeldCountableColorPath432.add_borel _ _ (ActualFirstHeldCountableColorPath432.const_borel _)
  apply ActualFirstHeldCountableColorPath432.scale_borel
  apply ActualFirstHeldCountableColorPath432.mul_borel _ _
    (actualFirstHeldBarePhysicalBlockBorel432 _ _ _ _ _ _ (actualFirstBareWilsonHBorel432 U hU cut))
  apply ActualFirstHeldCountableColorPath432.series_borel
  intro j
  apply ActualFirstHeldCountableColorPath432.series_borel
  intro r
  by_cases hr:r<actualBareSignBlockLength
  · simp only [if_pos hr]
    exact ActualFirstHeldCountableColorPath432.mul_borel _ _
      (ActualFirstHeldCountableColorPath432.pow_borel _
        (actualFirstHeldBarePhysicalBlockBorel432 _ _ _ _ _ _
          (actualFirstBareCapBorel432 U hU cut actualBareSignBlockLength)) j)
      (ActualFirstHeldCountableColorPath432.pow_borel _
        (actualFirstHeldBarePhysicalBlockBorel432 _ _ _ _ _ _
          (actualFirstBareSlackBorel432 U hU cut)) r)
  · simp only [if_neg hr]
    exact ActualFirstHeldCountableColorPath432.const_borel _

theorem actualFirstHeldBareProjectionAt432 (z0:Z)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(z:Z):
    (actualFirstHeldBareProjection432 U cut z0 readMap stride a).at z=
      actualBareInitialCutColorProjectionBank cut (U z) readMap stride a:=by
  unfold actualFirstHeldBareProjection432 actualBareInitialCutColorProjectionBank
  simp only [ActualFirstHeldCountableColorPath432.scale_at,ActualFirstHeldCountableColorPath432.add_at,
    ActualFirstHeldCountableColorPath432.const_at,ActualFirstHeldCountableColorPath432.mul_at,
    ActualFirstHeldCountableColorPath432.series_at,ActualFirstHeldCountableColorPath432.pow_at,
    actualFirstHeldBarePhysicalBlockAt432]
  congr 2
  funext j
  congr 1
  funext r
  by_cases hr:r<actualBareSignBlockLength
  · simp [hr,ActualFirstHeldCountableColorPath432.mul_at,ActualFirstHeldCountableColorPath432.pow_at,
      actualFirstHeldBarePhysicalBlockAt432]
  · simp [hr,ActualFirstHeldCountableColorPath432.const_at]


end
end Step17Source.Occupied.Marked
