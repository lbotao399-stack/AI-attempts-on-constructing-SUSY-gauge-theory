import Step05ActualFirstHeldCountableColorPathBorel432
import ActualOccupiedCountableCorrectedCompression432

/-! Literal physical AF/AG, Gram, corrector product, Neumann
inverse and KT, preserving original source and path types. Value
wave and spectral parameter can be held fixed; no new inverse
or column normalization. -/
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]{N M:ℕ+}{Read:Type}
local notation "HB" => ActualFirstHeldCountableColorPath432
local notation "F" => SpinSite N
local notation "C" => SpinSite M
local notation "P" => SpinCompression N M
open ActualFirstHeldCountableColorPath432
variable (S:HB Z F C Read)

def actualFirstHeldColorAF432 (w:ℂ):HB Z P F Read where
  shape:=actualColorAF S.shape w
  coeff z i j:=by
    cases i with
    | inl p=>exact fun _=>if p.val=j then 1 else 0
    | inr q=>exact fun path=>Complex.exp (w/2) • ((adj S).coeff z q.val j path)

theorem actualFirstHeldColorAFAt432 (w:ℂ)(z:Z):
    (actualFirstHeldColorAF432 S w).at z=actualColorAF (S.at z) w:=rfl

theorem actualFirstHeldColorAFBorel432 (w:ℂ)(hS:S.borel):
    (actualFirstHeldColorAF432 S w).borel:=by
  intro i j
  cases i with
  | inl p=>intro q a b;exact measurable_const
  | inr q=>intro p a b;exact measurable_const.mul (adj_borel S hS q.val j p a b)

def actualFirstHeldColorAG432 (w:ℂ):HB Z P C Read where
  shape:=actualColorAG S.shape w
  coeff z i j:=by
    cases i with
    | inl p=>exact fun path=>Complex.exp (w/2) • S.coeff z p.val j path
    | inr q=>exact fun _=>if q.val=j then 1 else 0

theorem actualFirstHeldColorAGAt432 (w:ℂ)(z:Z):
    (actualFirstHeldColorAG432 S w).at z=actualColorAG (S.at z) w:=rfl

theorem actualFirstHeldColorAGBorel432 (w:ℂ)(hS:S.borel):
    (actualFirstHeldColorAG432 S w).borel:=by
  intro i j
  cases i with
  | inl p=>intro q a b;exact measurable_const.mul (hS p.val j q a b)
  | inr q=>intro p a b;exact measurable_const

variable (Proj B:HB Z F F Read)(H:HB Z C C Read)

def actualFirstHeldColorGram432 (w:ℂ):HB Z P P Read:=
  let RF:=mul (actualFirstHeldColorAF432 S w) B
  let RFsharp:=adj (mul (actualFirstHeldColorAF432 S (star w)) B)
  let RG:=actualFirstHeldColorAG432 S w
  let RGsharp:=adj (actualFirstHeldColorAG432 S (star w))
  let Hc:=add (const ActualCountableColorPath.one) (scale (-1) H)
  add (mul (mul RF Proj) RFsharp) (mul (mul RG Hc) RGsharp)

theorem actualFirstHeldColorGramAt432 (w:ℂ)(z:Z):
    (actualFirstHeldColorGram432 S Proj B H w).at z=actualColorGram (S.at z) (Proj.at z) (B.at z) (H.at z) w:=by
  simp [actualFirstHeldColorGram432,actualColorGram,mul_at,add_at,scale_at,adj_at,const_at,
    actualFirstHeldColorAFAt432,actualFirstHeldColorAGAt432]

theorem actualFirstHeldColorGramBorel432 (w:ℂ)(hS:S.borel)(hP:Proj.borel)(hB:B.borel)(hH:H.borel):
    (actualFirstHeldColorGram432 S Proj B H w).borel:=by
  unfold actualFirstHeldColorGram432
  apply add_borel
  · exact mul_borel _ _
      (mul_borel _ _ (mul_borel _ _ (actualFirstHeldColorAFBorel432 S w hS) hB) hP)
      (adj_borel _ (mul_borel _ _ (actualFirstHeldColorAFBorel432 S (star w) hS) hB))
  · exact mul_borel _ _
      (mul_borel _ _ (actualFirstHeldColorAGBorel432 S w hS)
        (add_borel _ _ (const_borel _) (scale_borel _ _ hH)))
      (adj_borel _ (actualFirstHeldColorAGBorel432 S (star w) hS))

def actualFirstHeldCompressionProduct432 (w ζ:ℂ)(A:HB Z P P Read):HB Z P P Read:=
  mul (add (actualFirstHeldColorGram432 S Proj B H w) (scale (-ζ) (const ActualCountableColorPath.one))) A

theorem actualFirstHeldCompressionProductAt432 (w ζ:ℂ)(A:HB Z P P Read)(z:Z):
    (actualFirstHeldCompressionProduct432 S Proj B H w ζ A).at z=
      actualCompressionProductBank (S.at z) (Proj.at z) (B.at z) (H.at z) w ζ (A.at z):=by
  simp [actualFirstHeldCompressionProduct432,actualCompressionProductBank,mul_at,add_at,scale_at,const_at,
    actualFirstHeldColorGramAt432]

theorem actualFirstHeldCompressionProductBorel432 (w ζ:ℂ)(A:HB Z P P Read)
    (hS:S.borel)(hP:Proj.borel)(hB:B.borel)(hH:H.borel)(hA:A.borel):
    (actualFirstHeldCompressionProduct432 S Proj B H w ζ A).borel:=
  mul_borel _ _ (add_borel _ _ (actualFirstHeldColorGramBorel432 S Proj B H w hS hP hB hH)
    (scale_borel _ _ (const_borel _))) hA

def actualFirstHeldCompressionInverse432 (A E:HB Z P P Read):HB Z P P Read:=
  mul A (series (fun _=>1) (pow E))

theorem actualFirstHeldCompressionInverseAt432 (A E:HB Z P P Read)(z:Z):
    (actualFirstHeldCompressionInverse432 A E).at z=actualCompressionCountableInverse (A.at z) (E.at z):=by
  simp [actualFirstHeldCompressionInverse432,actualCompressionCountableInverse,mul_at,series_at,pow_at]

theorem actualFirstHeldCompressionInverseBorel432 (A E:HB Z P P Read)(hA:A.borel)(hE:E.borel):
    (actualFirstHeldCompressionInverse432 A E).borel:=
  mul_borel _ _ hA (series_borel _ _ (pow_borel _ hE))

def actualFirstHeldColorKT432 (A:HB Z P P Read)(w:ℂ):HB Z (F⊕C) P Read:=
  let F0:=mul (mul Proj (adj (mul (actualFirstHeldColorAF432 S (star w)) B))) A
  let C0:=mul (mul (add (const ActualCountableColorPath.one) (scale (-1) H))
    (adj (actualFirstHeldColorAG432 S (star w)))) A
  row F0 C0

theorem actualFirstHeldColorKTAt432 (A:HB Z P P Read)(w:ℂ)(z:Z):
    (actualFirstHeldColorKT432 S Proj B H A w).at z=
      actualColorKT (S.at z) (Proj.at z) (B.at z) (H.at z) (A.at z) w:=by
  simp [actualFirstHeldColorKT432,actualColorKT,mul_at,add_at,scale_at,const_at,adj_at,row_at,
    actualFirstHeldColorAFAt432,actualFirstHeldColorAGAt432]

theorem actualFirstHeldColorKTBorel432 (A:HB Z P P Read)(w:ℂ)
    (hS:S.borel)(hP:Proj.borel)(hB:B.borel)(hH:H.borel)(hA:A.borel):
    (actualFirstHeldColorKT432 S Proj B H A w).borel:=
  row_borel _ _
    (mul_borel _ _ (mul_borel _ _ hP (adj_borel _ (mul_borel _ _
      (actualFirstHeldColorAFBorel432 S (star w) hS) hB))) hA)
    (mul_borel _ _ (mul_borel _ _ (add_borel _ _ (const_borel _) (scale_borel _ _ hH))
      (adj_borel _ (actualFirstHeldColorAGBorel432 S (star w) hS))) hA)

def actualFirstHeldCompressionJointProduct432 (w:ℂ)(ζ:Z→ℂ)(z0:Z)(A:HB Z P P Read):HB Z P P Read:=
  mul (add (actualFirstHeldColorGram432 S Proj B H w)
    (scaleVariable (fun z=>-ζ z) z0 (const ActualCountableColorPath.one))) A

theorem actualFirstHeldCompressionJointProductAt432 (w:ℂ)(ζ:Z→ℂ)(z0:Z)(A:HB Z P P Read)(z:Z):
    (actualFirstHeldCompressionJointProduct432 S Proj B H w ζ z0 A).at z=
      actualCompressionProductBank (S.at z) (Proj.at z) (B.at z) (H.at z) w (ζ z) (A.at z):=by
  simp [actualFirstHeldCompressionJointProduct432,actualCompressionProductBank,mul_at,add_at,
    scaleVariable_at,const_at,actualFirstHeldColorGramAt432]

theorem actualFirstHeldCompressionJointProductBorel432 (w:ℂ)(ζ:Z→ℂ)(z0:Z)(A:HB Z P P Read)
    (hζ:Measurable ζ)(hS:S.borel)(hP:Proj.borel)(hB:B.borel)(hH:H.borel)(hA:A.borel):
    (actualFirstHeldCompressionJointProduct432 S Proj B H w ζ z0 A).borel:=
  mul_borel _ _ (add_borel _ _ (actualFirstHeldColorGramBorel432 S Proj B H w hS hP hB hH)
    (scaleVariable_borel _ _ _ hζ.neg (const_borel _))) hA


end
end Step17Source.Occupied.Marked
