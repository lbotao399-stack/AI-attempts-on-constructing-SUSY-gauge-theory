"""Free relative endpoint convention, checking actual geometric vs primary BV form."""
import sympy as s
u=s.symbols("u")
G=s.Function("G")(u)
# Formal representative derivative with primary p=-2D.
P=s.Function("P")(u)
# Primary eq-W-jet-edge for u=x-y and x,y independent.
x,y=s.symbols("x y")
Pxy=s.Function("P")(x-y)
primary_first=s.expand(-2*s.diff(Pxy,x))
primary_second=s.expand(-2*s.diff(Pxy,y))
p_u=-2*s.diff(P,u)
assert primary_first.subs(x-y,u).doit()==p_u
assert primary_second.subs(x-y,u).doit()==-p_u
# For b even first, ordinary opposite Ward <H b,c> + <b,H c>=0.
# For c odd first, <H c,b> - <c,H b>=0, and second form crosses odd c.
# Positive geometric raw relative covariances from Ring(11) and exact scalar: +p_u (b first), -p_u (c first).
geometric_b_jc=+p_u
geometric_jc_b=-p_u
assert geometric_b_jc==-primary_second.subs(x-y,u).doit()
assert geometric_jc_b==-primary_first.subs(x-y,u).doit()
# In exterior-first convention q(d H)-d H q=-d{q,H}=-bar∂.
graded_q_cross=-1
assert graded_q_cross==-1
# Comparison e^{-U} is the sign dictated by primary Q_BV=+bar∂ on local polynomial forms.
comparison_form1=-1
assert graded_q_cross*comparison_form1==1
assert comparison_form1*geometric_b_jc==primary_second.subs(x-y,u).doit()
assert comparison_form1*geometric_jc_b==primary_first.subs(x-y,u).doit()
print("PASS geometric literal edge factor -1, plus-bar∂ comparison factor +1 in both orders")
print("Scope: derivative endpoint and form convention only; no actual heat-marked homotopy matching.")
