# C15 actual integrated single-link Wilson/Pf angular envelope

Same N6→2 original first bare AP Schur saturation at fixed V, original
complete tags, β_W=8 and independent z=log2 as
c15_w5_native_saturated_denominator_sharpening.md SHA
e3284c17df2dc5742a0c1c68379e8f99b01c2de356acd846e6701fa1c038958c.
Actual note15 Q1 path geometry and Q4/Q5 at pin
17afe8b9a789252b287ff4faab11af546ad16052. No E07 inputs.

**Avoid the worst Wilson/Pf likelihood-ratio exponent.**
Fix all other fine links, and choose the actual temporal link x0=1→2
in one spatial column. Original centered Q never uses it, and genuine
lifted operator difference has rank ≤8, as proved in the preceding
note. Write that link as q∈S³. Its positive lifted normalized Pf
p(q) is an actual sphere polynomial of degree ≤8 in the fundamental
quaternion coordinates. Proof: choose a reference q0; its skew block
perturbation C_f δD(q) has rank ≤8 for EACH q and entries polynomial
of degree ≤2 (Adjoint SU2 rotation). The Grassmann expansion of
Pf(A0+δA(q)) therefore has powers of its δ 2-form only up through
k=4 (all higher alternating wedges vanish pointwise on the sphere);
it is represented on S³ by the degree≤8 scalar polynomial with
those four powers, even though the rank-eight support can vary
with q. This rank statement does not assert any sign for unlifted Pf.
The same gauge seam and original charge orientation are maintained.

The six actual Wilson plaquettes depending on q have exact conditional
density proportional to exp(W·q), W the sum of their actual unit
staple quaternions times β_W. Their plaquette dagger orientations
alter the quaternions but not the affine form. Hence r=||W||≤48.
Put t=r+W·q∈[0,96]. The exact relative remainder of replacing
exp(t) by Σ_{n=0}^{109}t^n/n! is the upper Poisson(t) tail;
Chebyshev gives P(Poisson(t)≥110)≤96/14²<1/2 for every t≤96.
In particular exp(W·q) is squeezed between
e^-r P109(t) and 2e^-r P109(t). This approximation has
positive coefficients, not a cancellation-prone Laurent cutoff.
It is a conditional integral datum for the ORIGINAL Wilson
angular law, not a prior-Haar law.

The nonnegative p(q)P109(t(q)) is thus a sphere polynomial degree ≤117.
For a nonnegative polynomial f whose S³ harmonic degrees are ≤D,
the reproducing kernel in normalized Haar with that finite band gives
   sup f ≤ dim(H_≤D) ∫ f.
Indeed the diagonal of the orthogonal reproducing kernel is constant by
rotation invariance, equals the dimension; Cauchy gives the absolute
off-diagonal bound by the same dimension. Nonnegativity is used
when replacing the absolute L1 by the integral. At D=117 the actual
dimension Σ_{n=0}^117(n+1)^2=554659. The true conditional native
complete tag-summed K changes density by at most 2^128 at fixed V
(the previous actual complete kernel ratio), which is still paid.
Consequently the actual one-link conditional density of q under
the original positive lift μ is bounded above by
   C_angle = 2^129 × 554659
relative to Haar, uniformly at −1/324≤m≤0, without
the earlier factors e^96 or 131^4. This argument does not invent
any tag-response smoothness across cutoff. Integrating all other
links preserves the conditional event bounds by the tower property.

**One majority event, not 216 sequential low-probability constraints.**
Given any exterior the scalar temporal winding trace is a real
coordinate of a Haar translate/inverse of q. Its base density
(2/π)sqrt(1−x²)≤1. Put d0=1/(864 C_angle).
Under the TRUE lifted fixed-V μ the union of columns with
|τ(H_x)|≤d0 then has probability at most
216 × 2 C_angle d0 = 1/2, without conditional independence.
On its complement the actual AP temporal gap is at least
1−cos(2 arcsin(d0)/6) ≥ d0²/72, using the elementary
quadratic cosine bound and π<4. For a=−m≤d0²/144 the true
unlifted D_W is accretive with gap ≥d0²/144 there. Thus
positive Pf by mass continuation and Q5 inverse identity give
P0≥(d0²/145)^96 on this actual majority event.
Pay the original small negative tail using
μ(P0<0)≤5184 C_angle sqrt(a) and the prior two-deficient-
singular-values Schur estimate |P0|≤4225 a 2^95
on its true negative locus (a≤1/4225). This yields
 E_μ P0 ≥ (1/2)(d0²/145)^96
                −5184 C_angle·4225·2^95 a^(3/2).
The exact replay gives the sufficient true fixed-V interval
−2^-20844 ≤ m ≤ 0 with at least half the displayed positive
first term; m>0 was separately proved uniformly.
This integrates actual Wilson/Pf support bounds, removes
the explicit Pf rank exponent and sequential coverage cost,
but is STILL mathematically tiny. No practical mass window
can be inferred from this worst-case C_angle.

**What would yield a relevant same-law conditional angular bound.**
At a particular actual exterior, export p(q)'s degree≤8 Fourier/
polynomial coefficients (from the four low-rank Pf wedge terms)
and the exact Wilson staple W. After use of the positive Wilson
polynomial with exact rational coefficient enclosures, rotate
the actual winding trace into a specified coordinate t; spherical
integration over the orthogonal S² sends the resulting polynomial
to a univariate polynomial in t times sqrt(1−t²). This follows
by vanishing odd moments and replacing even transverse moments
by their exact Haar constants times powers of 1−t². Thus true
Wilson/Pf slices admit deterministic incomplete-beta intervals
for the bad-winding mass, with independently tight Wilson
truncation. However to use those intervals at fixed V one must
still export SAME native complete K ratios or its positively
enclosed conditional angular slice moments (including all tags
and cutoffs). If K bounds are wide, the weighted bad event is
not certified. Also supply a useful positive spectral event
for the ACTUAL exterior law, not only analytic data at the
identity configuration. The coefficient identity alone is
not an actual ambient slice-deck acquisition. At physical
negative scale e.g. 1/2592 these current bounds say nothing;
no operational positivity milestone is claimed. No sampling,
GPU or Git.

