import XuGap.MagneticFock947
namespace XuGap.ActualNativeFockWord
noncomputable section
open scoped BigOperators
open XuGap.MagneticFock947

def fockNorm {n:ℕ} (f:Fock n):ℝ := Real.sqrt (energy f)
def vecNorm {n:ℕ} (v:Fin n→ℂ):ℝ := Real.sqrt (particleEnergy v)

theorem fockNorm_nonneg {n:ℕ} (f:Fock n):0≤fockNorm f:=Real.sqrt_nonneg _
theorem vecNorm_nonneg {n:ℕ} (v:Fin n→ℂ):0≤vecNorm v:=Real.sqrt_nonneg _

theorem fockNorm_create_le {n:ℕ} (v:Fin n→ℂ) (f:Fock n):
    fockNorm (createVec v f)≤vecNorm v*fockNorm f:=by
  unfold fockNorm vecNorm
  rw [←Real.sqrt_mul (by unfold particleEnergy; positivity)]
  exact Real.sqrt_le_sqrt (createVec_energy_le v f)

theorem fockNorm_annihilate_le {n:ℕ} (v:Fin n→ℂ) (f:Fock n):
    fockNorm (annihilateVec v f)≤vecNorm v*fockNorm f:=by
  unfold fockNorm vecNorm
  rw [←Real.sqrt_mul (by unfold particleEnergy; positivity)]
  exact Real.sqrt_le_sqrt (annihilateVec_energy_le v f)

theorem fockNorm_point_le {n:ℕ} (f:Fock n) (o:Occupation n):
    ‖f o‖≤fockNorm f:=by
  unfold fockNorm
  calc
    ‖f o‖=Real.sqrt (‖f o‖^2):=(Real.sqrt_sq (norm_nonneg _)).symm
    _≤Real.sqrt (energy f):=Real.sqrt_le_sqrt (Finset.single_le_sum
      (fun i _=>sq_nonneg ‖f i‖) (Finset.mem_univ o))

def actVector {n:ℕ} (v:Bool×(Fin n→ℂ)):Fock n→ₗ[ℂ] Fock n :=
  if v.1 then createVec v.2 else annihilateVec v.2

def vectorWord {n:ℕ} :List (Bool×(Fin n→ℂ))→Fock n→Fock n
  | [],f=>f
  | a::as,f=>actVector a (vectorWord as f)

theorem actVector_norm_le {n:ℕ} (v:Bool×(Fin n→ℂ)) (f:Fock n):
    fockNorm (actVector v f)≤vecNorm v.2*fockNorm f:=by
  rcases v with ⟨b,v⟩
  cases b
  · exact fockNorm_annihilate_le v f
  · exact fockNorm_create_le v f

theorem vectorWord_norm_le {n:ℕ} (w:List (Bool×(Fin n→ℂ))) (f:Fock n):
    fockNorm (vectorWord w f)≤(w.map (fun v=>vecNorm v.2)).prod*fockNorm f:=by
  induction w with
  | nil=>simp [vectorWord]
  | cons a as ih=>
      simp only [vectorWord,List.map_cons,List.prod_cons]
      calc
        _≤vecNorm a.2*fockNorm (vectorWord as f):=actVector_norm_le a _
        _≤vecNorm a.2*((as.map fun v=>vecNorm v.2).prod*fockNorm f):=
          mul_le_mul_of_nonneg_left ih (vecNorm_nonneg _)
        _=_:=mul_assoc _ _ _ |>.symm
end
end XuGap.ActualNativeFockWord
#print axioms XuGap.ActualNativeFockWord.fockNorm_nonneg
#print axioms XuGap.ActualNativeFockWord.vecNorm_nonneg
#print axioms XuGap.ActualNativeFockWord.fockNorm_create_le
#print axioms XuGap.ActualNativeFockWord.fockNorm_annihilate_le
#print axioms XuGap.ActualNativeFockWord.fockNorm_point_le
#print axioms XuGap.ActualNativeFockWord.actVector_norm_le
#print axioms XuGap.ActualNativeFockWord.vectorWord_norm_le
