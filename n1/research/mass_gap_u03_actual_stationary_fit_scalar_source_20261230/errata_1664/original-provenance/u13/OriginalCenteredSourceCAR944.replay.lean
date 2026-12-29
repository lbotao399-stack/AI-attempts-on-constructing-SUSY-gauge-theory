import U13OriginalSeriesCapsCombined

/-! Exact initial and triangular transported centered source letters use
complementary particle/hole subspaces. Ordinary CAR contractions with
external probes remain the literal original CarExchange. -/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace
open Matrix Module Submodule
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Config)
variable {n:ℕ} [NeZero n] {U:Config n} {B:ℝ} {d:Band U B}

theorem originalCenteredInitialOrthogonal944 (z v:Fields n):
    ⟪hole d z,particle d v⟫_ℂ=0:=by
  rw [hole,particle,inner_sub_right,onFields_star,d.hH]
  have h:onFields d.H (onFields d.H v)=onFields d.H v:=by
    rw [onFields_mul,d.hh]
  rw [onFields_star,d.hH,h,sub_self]

theorem originalCenteredFinalOrthogonal944 (T:BandSlope d) (z v:Fields n):
    ⟪removal d T z,birth d T v⟫_ℂ=0:=by
  unfold removal
  rw [inner_add_left,LinearMap.adjoint_inner_left]
  rw [←inner_add_right]
  have h:birth d T v+T.X (birth d T v)=particle d v:=(T.inverse (particle d v)).2
  rw [h]
  exact originalCenteredInitialOrthogonal944 z v

theorem originalCenteredFinalMixedCAR944 (T:BandSlope d) (z v:Fields n) (f:State n):
    eraseField (removal d T z) (insertField (birth d T v) f)+
      insertField (birth d T v) (eraseField (removal d T z) f)=0:=by
  rw [field_car,originalCenteredFinalOrthogonal944 T z v,zero_smul]

#print axioms originalCenteredInitialOrthogonal944
#print axioms originalCenteredFinalOrthogonal944
#print axioms originalCenteredFinalMixedCAR944
end XuGap.MagneticGrid
