import XuGap.OriginalRawComparisonNormal944

/-! Stable grouping of RAW comparison letters by complete canonical
coordinate. Across different modes only a sign is paid. Equal-mode
order is retained, and supports remain external to this exact read. -/
namespace XuGap.MagneticFock947
noncomputable section
variable {n:ℕ}
abbrev RawComparisonSlot944 (n:ℕ):Type:=Fin n×Bool

def originalRawComparisonWord944 :List (RawComparisonSlot944 n)→RawComparisonOp n
 | []=>1
 | z::l=>originalRawComparisonLetter944 z.1 z.2*originalRawComparisonWord944 l

theorem originalRawComparisonAppend944 (l r:List (RawComparisonSlot944 n)):
    originalRawComparisonWord944 (l++r)=originalRawComparisonWord944 l*originalRawComparisonWord944 r:=by
  induction l with
  | nil=>simp [originalRawComparisonWord944]
  | cons z l ih=>simp [originalRawComparisonWord944,ih,mul_assoc]

theorem originalRawComparisonCross944 (z:RawComparisonSlot944 n) (l:List (RawComparisonSlot944 n))
    (h:∀ w∈l,z.1≠w.1):
    originalRawComparisonLetter944 z.1 z.2*originalRawComparisonWord944 l=
      ((-1:ℂ)^l.length) • (originalRawComparisonWord944 l*originalRawComparisonLetter944 z.1 z.2):=by
  induction l with
  | nil=>simp [originalRawComparisonWord944]
  | cons w l ih=>
    have hzw:=h w (by simp)
    have ht:=ih (fun v hv=>h v (List.mem_cons_of_mem _ hv))
    simp only [originalRawComparisonWord944,List.length_cons,pow_succ]
    rw [←mul_assoc,originalRawComparisonDistinct944 z.1 w.1 hzw]
    calc
      _= -(originalRawComparisonLetter944 w.1 w.2*(originalRawComparisonLetter944 z.1 z.2*originalRawComparisonWord944 l)):=by apply LinearMap.ext; intro f; rfl
      _= -(((-1:ℂ)^l.length) • (originalRawComparisonLetter944 w.1 w.2*(originalRawComparisonWord944 l*originalRawComparisonLetter944 z.1 z.2))):=by rw [ht,mul_smul_comm]
      _=_:=by rw [mul_neg,mul_one]; apply LinearMap.ext; intro f; funext o; simp [LinearMap.smul_apply,smul_eq_mul]

/-- Move all letters of the given mode to the front, preserving their
relative order and also the original order of all other modes. -/
def originalRawGroupSign944 (i:Fin n):List (RawComparisonSlot944 n)→ℂ
 | []=>1
 | z::l=> if z.1=i then originalRawGroupSign944 i l
   else originalRawGroupSign944 i l * (-1:ℂ) ^ (l.filter (fun w=>w.1==i)).length

theorem originalRawGroupSignNorm944 (i:Fin n) (l:List (RawComparisonSlot944 n)):
    ‖originalRawGroupSign944 i l‖=1:=by
  induction l with
  | nil=>simp [originalRawGroupSign944]
  | cons z l ih=>by_cases hz:z.1=i <;> simp [originalRawGroupSign944,hz,ih,norm_mul,norm_pow]

theorem originalRawGroupMode944 (i:Fin n) (l:List (RawComparisonSlot944 n)):
    originalRawComparisonWord944 l=originalRawGroupSign944 i l •
      (originalRawComparisonWord944 (l.filter (fun z=>z.1==i))*
        originalRawComparisonWord944 (l.filter (fun z=>!(z.1==i)))):=by
  induction l with
  | nil=>simp [originalRawComparisonWord944,originalRawGroupSign944]
  | cons z l ih=>
    by_cases hi:z.1=i
    · simp [originalRawComparisonWord944,originalRawGroupSign944,hi,ih,mul_assoc,mul_smul_comm]
    · have hz:∀ w∈l.filter (fun z=>z.1==i),z.1≠w.1:=by
        intro w hw e
        have hw':w.1=i:=by simpa using (List.mem_filter.mp hw).2
        exact hi (e.trans hw')
      have hc:=originalRawComparisonCross944 z (l.filter (fun z=>z.1==i)) hz
      simp only [originalRawComparisonWord944,originalRawGroupSign944,hi,if_false]
      simp only [List.filter_cons,beq_iff_eq,hi,decide_false, Bool.false_eq_true,if_false,Bool.not_false,if_true,
        originalRawComparisonWord944,ih,mul_smul_comm]
      rw [←mul_assoc (originalRawComparisonLetter944 z.1 z.2),hc,smul_mul_assoc,smul_smul]
      simp [hi,originalRawComparisonWord944,mul_assoc]

#print axioms originalRawComparisonAppend944
#print axioms originalRawComparisonCross944
#print axioms originalRawGroupSignNorm944
#print axioms originalRawGroupMode944
end
end XuGap.MagneticFock947
