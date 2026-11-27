# C15 deterministic masked leaf jets on the true four-center separator

Original October fixed terminal kernel at 3456e5e75cf8d4cd558955a5c7638fba2d68f464,
Block.lean b5b53828c5fb3fe94e1a69a4b0a24625371290ad 32–51,53–79,
History.lean 33365810cb4e12dac569e2e3b8d5436268614c0f 120–128.
Original N6→2 AP, z=log2 finite diagnostic, four true coarse
centers a,b,c,d with actual output marks a→c (λ), b→d (τ).
Use the exact fine forest section (c15_w5_outer_forest_certificate.md,
6f9ce6e2194cba1218cc683d931e8a5ca3d864d98233b6be528abd8733f5f919)
and genuine leave/interior orbit fields of
c15_w5_four_s3_cycle_transfer.md
118620b562e5f9b3defaf6e7d1fd53e089f00aa6fd3d3d107aa2f5e2162d031a.
The actual first lifted bare m=0 body is positive; a signed version
below is only conditional on a real integrable invariant signed body.

At each fixed actual forest section U, full frozen native tag,
and remaining root gauges h,k (at a,d), the two actual leaf gauges
g_b,g_c are independently weighted by exp(W_b·g_b),exp(W_c·g_c)
given those roots. Both true shared labels from each root into the
leaf are retained. For the original b→d marked τ angle, before
integrating g_b, its scaled score is σ=ell·g_b, where
ell=(∂τ W_b)_origin/z has norm 1 (unit Lie generator acting
on exactly one true retained label; it includes k and the
original connector quaternion). Construct a computational positive
partition of unity
  M_+=(1+σ)/2, M_-=(1−σ)/2.
Crucially both masks use the **origin** ℓ and are frozen in all
ordered angle differentiation. They are not a moving physical
field selector or a hard-threshold event, and neither mask
alone defines the physical result. Their sum recovers the
original unmasked raw jet exactly.

Let Z(W)=∫_S³ exp(W·g)dg, V(W)=∇Z(W), and H(W)=∇²Z(W).
Exact true masked leaf mass and true scaled τ derivative:
  Z_b^± = [Z(W_b) ± ell·V(W_b)]/2,
  Y_b^± = [ell·V(W_b) ± ell^T H(W_b) ell]/2.
These are raw outputs of the same original Haar leaf
kernel. Summing the signs recovers (Z,ell·V); deleting the
second-moment term from either derivative fails even on
the actual flat test below. The σ insertions remain marked
at the true original τ label. These formulas follow by
direct integrating M_± and M_±σ without differentiating
the mask. Write u=||W||² and let Z_u,Z_uu be derivatives
of the positive radial series in u; then
  V=2 Z_u W, H=2 Z_u I+4 Z_uu W W^T,
valid even at u=0.

Keep the other true leaf c at the same roots with unmasked
Z_c and scaled λ raw derivative Y_c. Then the raw four jet
for each mask is exactly the common root integral of
 (Z_b^± Z_c, Z_b^± Y_c, Y_b^± Z_c, Y_b^± Y_c)
times its native root and exterior likelihood. If h is the
complete gauge-invariant χχ coefficient, multiply all four
entries by h before the original remaining fields/tags
integration, giving the other four jets. Therefore the
smaller factor block closes analytically, maintaining the
same signed normalization and deterministic raw intervals.
One can replace the affine masks by frozen polynomial
masks of higher degree using higher tensor derivatives of Z;
the score differentiation again must not move the mask.

**Uniform conditional Jordan cost.** At this exact native
four-center geometry b has four external labels and 2+2
root-incident actual originals, hence ||W_b||≤8z<6 on every
frozen tag and residual geometry, not just the controls.
Under its positive Haar tilt the radial mean length is
m(r)=Z_r'/Z, monotone since m'(r) is a variance of a coordinate.
Exact rational series outward enclosures prove m(6)<4/5.
Therefore every true leaf orbit at every remaining input has
   1/10 < E[M_± | U, tag, h,k] < 9/10 .
For a genuinely signed real incoming invariant body, the
sign is constant along the integrated fine gauge orbit:
multiplication by native likelihood changes magnitudes, not
the sign. The deterministic Haar averaging therefore acts
separately on the original positive and negative Jordan channels.
For any unresolved measurable set B **in the residual variables**
(and particular fixed native label groups, provided they stay
fixed under the orbit), each masked negative or positive
Jordan mass is >1/10 and <9/10 of its ORIGINAL corresponding
unmasked mass if it was nonzero. The analogous non-strict
inequality handles zero. If the unresolved condition cuts
the leaf orbit itself this particular lower bound does not apply.
Consequently a positivity surrogate for a masked orbit cannot
remove a nonzero negative mass: replacing its signed measure
by its positive part loses at least one tenth of the original
negative mass on that B. More generally even going from
ν to |ν| changes the zero raw jet by 2 times negative mass
before denominator division. This is a quantitative cost
conditional on true B_-, not an estimate of actual whole-law
B_- or of its ratio to signed Z. Both masks and both nonzero
Jordan channels must contribute to the exact raw signed
quotient and the externally certified Btv vs signed Z invoice
of c15_w5_signed_ambient_jordan_gate.md.

**Native exact replay.** At flat U=I and root h=k=I, with
the actual V and true signed orientation of the b→d mark,
W_b=z(7e0+e1), ell=−e0. Exact positive Bessel series with
outward rational log2 bounds certify
 E M_+ ∈(.14,.16); E σ² ∈(.5,.7) with strictly positive
variance. Conditional raw derivative includes the displayed
nonzero second-moment correction. This is a true native
four-center leaf fiber, not a computed ambient moment.
No claims beyond analytic leaf integration, invariant raw
Jordan accounting, and the fixed-body conditional lower
cost; no samples, GPU, Git or Calendar.

