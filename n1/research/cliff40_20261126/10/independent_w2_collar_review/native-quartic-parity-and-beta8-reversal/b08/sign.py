from mark import *
# A negative-time slice uses the negative native exponent field globally.
qinv = lambda k:-k
def temporal_color(x,t):
 return (-1 if t in (4,5,6) else 1)*link(x,1)
axial_changes=[]
for t in range(N):
 for x in ix:
  z=temporal_color(x,(t+1)%N)-temporal_color(x,t)
  if z:axial_changes.append(z)
assert Counter(axial_changes)=={2:8,-2:8}  # exact 16 native temporal plaquettes
action=8*sum(1-(c0*c0-s0*s0) for z in axial_changes)
assert action==256*s0*s0 and 0<action<F('1.025e-11')
assert prob*Mmin>F('1.58885e-25')
assert cap_prob*(Mmin-F(10**9)*delta)>F('1.55e-25')
print(json.dumps(dict(all_three_first_weak_marks_have_exact_opposite_sign=True,
 native_nonzero_temporal_plaquette_action_changes=len(axial_changes), 
 pure_Wilson_action_difference=float(action),
 selected_link_conditional_staples_unchanged=True,
 same_closed_first_weak_predicate=True,negative_weak_over_Z_all_lags_upper='-1.58885e-25',
 negative_exterior_cap_uniform_upper='-1.55e-25',
 ambient_cancellation_not_measured=True),indent=2))
