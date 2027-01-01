import ActualPortPairedHeatScalar432
/-! Literal thermal occupation scalar is exactly the positive
tanh CFC multiplier for each paired Hermitian eigenvalue. -/
namespace Paper
noncomputable section
theorem actualPortHeatLogistic432(x:ℝ):
    Real.exp (2*x)/(1+Real.exp (2*x))=(1+Real.tanh x)/2:=by
  rw [Real.tanh_eq]
  have h0:Real.exp x+Real.exp (-x)≠0:=ne_of_gt (by positivity)
  have h1:1+Real.exp (2*x)≠0:=ne_of_gt (by positivity)
  have he:Real.exp (2*x)=Real.exp x*Real.exp x:=by rw [←Real.exp_add];congr 1;ring
  have hn:Real.exp x*Real.exp (-x)=1:=by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  field_simp
  calc
    _=2*Real.exp (2*x)*(Real.exp x+Real.exp (-x)):=by ring
    _=2*Real.exp x*(1+Real.exp (2*x)):=by
      rw [he]
      calc
        _=2*Real.exp x*(Real.exp x*Real.exp x+Real.exp x*Real.exp (-x)):=by ring
        _ = _ :=by rw [hn];ring
    _ = _ :=by ring
end
end Paper
#print axioms Paper.actualPortHeatLogistic432
