# C15: exact joint Wilson star at one true exterior; remaining weighted gate

N=6→2 AP, m=−1/2592, Wilson β_W=8, separately z=log 2, original
fixed V and all labels as in the weighted-star and Fejér notes. This
is not an ambient or Calendar result.

Choose the actual time 1→2 fine temporal chain for each member of
the spatial star S={0,±e1,±e2,±e3} in (Z/6)^3. Hold all genuine
spatial links and other temporal layers equal to I; at time 1→2
set the outside temporal links to T=iσ3, keeping the seven native
links q_i variable. The exterior is an actual compact configuration,
not a claim of substantial mass under the ambient conditional law.
The fine AP fermion boundary is unmodified. The seven compact
column holonomies are q_i, and the events are |Re q_i|≤1/4.

The only variable Wilson plaquettes are the 36 elementary
time-spatial plaquettes on the cut: exactly 6 internal star spokes
and 30 boundary edges, with each leaf touching five external
neighbors and the root touching none. Their β=8 positive exponent
apart from constants is precisely
  W(q)=8 Σ_{i=1}^6 [q_0·q_i+5 T·q_i].
Here the identity spatial links make each plaquette Re(q_i q_j^−1);
the two signed spatial directions are counted as distinct
plaquettes, not as opposite descriptions of the same edge.
The loss coordinate is orthogonal to T.

Let L(q) be the true oriented positive lifted Pf of the original
operator on this exterior. The same degree-eight update applies to
each intercell link; L is even separately in each q_i and has
multidegree at most (8,...,8). Positivity holds since m>−1/54, not
because the unlifted Pf is positive. Let Kbar(q) be the exact
full-label 16-center gauge average at fixed V. It cannot simply be
dropped from the conditional ratio. For each unoriented seven-link
point q define the two explicit 128-term factors
  M(q)=2^−7 Σ_ε exp[W(εq)],
  A(q)= [Σ_ε exp[W(εq)] Kbar(εq)]/[Σ_ε exp[W(εq)]].
Then the exact conditional star probability under the gauge-averaged
reference is the quotient of integrals of L·M·A, restricted vs
unrestricted. A is even in each q_i and lies between corresponding
minimum and maximum Kbar on that exact finite sign orbit. The finite
sign-marginal M is
  1/2 Σ_{s=±1} ∏_{i=1}^6 cosh(8[s q_0·q_i+5T·q_i]).
The product reduction is valid for M, not for A or L; all three use
the same q and original measure. Center averaging refers to fine
periodic gauge transformations, while the independent sign flips in
this exact conditional comparison are only Haar-preserving changes
of the selected physical links. These must not be conflated.

One concrete analytic diagnostic on this genuine exterior:
with all other q held at T, the single-column Wilson factor is
exp(48 T·q), concentrated around a trace-zero direction.
For Haar on S³ write y=T·q and x=Re q. An exact integration by parts
on [-1,1] with derivative of (1−y²)^{3/2} exp(r y) gives
  r E(1−y²)=3 E y <3.
Conditional spherical symmetry gives E x²=E(1−y²)/3<1/r.
Thus even without trigonometric envelope, the true Wilson factor
alone has P(|x|≤1/4)>1−16/48=2/3 on this real slice. For a leaf
with variable root, the true Wilson field vector is 8(q_0+5T),
norm ≥32, longitudinal component along Re bounded by 1/4 of the
root's absolute trace times 8 on the bad-root event. This concrete
calculation explains why a product-Haar or center-aligned-low-curvature
heuristic cannot certify diagnostic stars: actual Wilson reweighting
can favor the bad slice. It is NOT a lower bound for L·M·A or a high
probability certificate under the full signed/positive lifted law.

Executable geometry and exact arithmetic check accompany this note.
To complete the native diagnostic comparison one needs weighted
integrated conditional moments at least for L(q)·A(q) against both
M(q) dq and 1_bad M(q) dq (and then their distribution over genuine
exteriors). A certified positive enclosure may use A on complete
sign orbits with exact common tags and weighted polynomial moments
of L at fixed exterior instead of applying the static global
94^4 oscillation; independent leaves or replacing A by its bare-Haar
expectation is not justified. No such native A deck is present
in these artifacts. Thus neither diagnostic positivity nor a
high conditional bad-star probability under the full law is asserted.
