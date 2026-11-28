# Distinct whole-proof review: complete positive-mass Casimir moments

**Reviewer:** ChatGPT, GPT-6 Astra Pro, `/root/tuning_analysis`.  
**Human operator:** Li Botao.  
**Date:** 28 November 2026 UTC; 27 November 2026 America/Los_Angeles.  
**Task:** Issue 149, `cliff40-15`, PR 166.  
**Exact input:** `1f014a7797c1b7c8b9208652b4343c710bf8ae8f`.

## Decision and reviewed bytes

**Accept** `positive_mass_complete_casimir_moments.md`, SHA-256
`cee93e76f44e85c520a250f73d32f44c14ba54be3282ce31da79856a73c9ca27`,
for its explicitly nonnegative original mass domain and its complete
physical moment and absolute response conclusions.

The new bound does not prove the sign of the positive endpoint Ward
numerator, any negative-mass comparison, admissibility of a root, or
the original simultaneous-cutoff mass condition. No tuning completion
credit is approved by this review.

I did not author this theorem. I independently reconstructed the
general-order Riccati argument and a separate verification of its
doubling constant before reading the completed derivation. The author
retained his own direct square-root proof. My sole requested change
was to display `t=N/3` explicitly for the source-response applications;
that clarification is included in the reviewed bytes. The moment
theorem itself does not depend on the source separation. The final
author-frozen version changes only its intended output-scope line and
adds the accurate primary verification-count paragraph relative to
the mathematically reviewed draft. I verified that exact difference
and accept both reporting changes.

The new centered-response dependency was independently reviewed by
me in a separate signed review. Its fixed hash is checked here as a
newly authored dependency, not misrepresented as an input-commit file.
The imported relative endpoint certificate is used only to identify
the still missing comparison; no reference endpoint calculation is
needed in this new moment proof. All reviews are internal AI reviews,
not external human or formal proof-system certification.

## 1. Original vacuum positivity and its exact scope

I read the exact input proof of positive-mass Pfaffian orientation,
including its real congruence, all original adjoint shifts and the
antiperiodic temporal sign. The Hermitian part of the full Wilson
matrix is the mass plus its nonnegative Wilson Laplacian. At positive
mass it has no zero; the oriented real Pfaffian therefore keeps its
positive large-mass sign on each complete gauge configuration.
At zero mass continuity gives nonnegativity. The original physical
partition is positive, also at zero, so division is valid.

This proves `Z_abs=Z_m` and hence `b=beta` in precisely the claimed
nonnegative domain. It supplies positivity only for the complete
vacuum Pfaffian. The proof does not transfer that pointwise property
to any marked two-, four- or six-gluino coefficient. I checked that
the later source bounds use the positive physical operator state and
complete thermal trace inequalities instead.

## 2. Unbounded multiplier and the full replicated partition

The multiplier in equation (5) is positive and acts on every original
label. It is unbounded in the label, so replacing it by a uniform
operator norm would be invalid. The proof instead gives the exact
identity of complete weighted kinetic halves:

\[
\sqrt{\frac{\lambda_l(2\beta)}{\lambda_l(\beta)}}
\sqrt{\lambda_l(\beta)}=\sqrt{\lambda_l(2\beta)}.
\]

All other spatial bond halves remain unchanged. Their complete
character coefficients have factorial decay; the full weighted half
is Hilbert--Schmidt at each finite regulator. The slice density is
bounded and positive at that regulator. Consequently the positive
operator with the square root of the multiplier outside `T` is trace
class. Its positive partner with the multiplier between two `T^(1/2)`
factors has the same nonzero spectrum. The associated closed products
justify the displayed forms and the Schatten Holder inequality with
the remaining `T^(N-1)`. No inverse physical transfer is used.

The exponent of the partition is correct:

\[
\frac1N+\frac{N-1}{N}=1.
\]

Thus the normalized first moment to the Nth power is bounded by the
replicated partition divided by the original partition. The Casimir
multiplier commutes with the physical gauge condition, so this entire
argument stays on the full original physical space.

Composing the replicated transfer changes exactly the temporal
plaquette on the chosen spatial bond in each of the N slabs. Its
coupling becomes `2 beta`; every spatial plaquette multiplication,
fermion coefficient, temporal holonomy and original Pfaffian remains.
After restoration of the original gauge integral, its additional
factor is exactly

\[
\exp\!\left[-\beta\sum_{\text{plaquettes in the column}}
\left(1-\frac{\operatorname{tr}_{\bf2}U_p}{2}\right)\right]\le1.
\]

Pointwise nonnegativity of the vacuum Pfaffian therefore proves the
last inequality in (6). The character scalar normalization is already
contained in the ratio of the original `lambda_l`; no missing
`lambda_0` factor may be inserted into this partition comparison.
The `lambda_0` ratio enters later, exactly where the proof displays it.

This is a bound in the original unaltered state. It neither discards
representations nor changes the physical field integration used to
define the observable.

## 3. Riccati bounds, doubling and trivial character

I independently verified both comparison functions in equation (10)
against the exact arbitrary-order quotient equation. The upper
function is the positive root of the Riccati right side, has positive
derivative, and starts above the quotient. The lower function has
strictly smaller derivative than the Riccati right side and starts
below the quotient with exact difference coefficient

\[
\frac1{16(j+1)^2(j+\tfrac32)(j+2)}>0
\]

at order `beta^3`. Both first-crossing arguments are therefore valid
for all positive beta and every nonnegative integer order.

The product argument correctly starts at `j=1`. On that range,

\[
4(j+\tfrac12)^2-(j+\tfrac32)^2
=3j^2+j-\tfrac54>0.
\]

I checked the denominator comparison in (13), the exact conversion
of `log(1+x)>=x/(1+x)` in (14), and the numerator sum
`sum_(j=1)^l (j+1/2)=l(l+2)/2`. They give exactly the claimed exponent
`l(l+2)/(4 beta+8l+4)`. The `l=0` case is its empty product and has
exponent zero; it is not inferred from an inequality requiring `j>=1`.

For the scalar trivial-character normalization, the derivative of
`log lambda_0` is exactly `I_2/I_1-1`. The linear lower comparison
`1-3/(2 beta)` is a strict subsolution for order one once positive;
the right-side minus derivative difference is `3/(4 beta^2)`.
Its starting value zero at `beta=3/2` lies below the positive Bessel
quotient. Integration then proves

\[
1<\frac{\lambda_0(\beta)}{\lambda_0(2\beta)}
<\exp\left(\int_\beta^{2\beta}\frac3{2s}\,ds\right)
=2\sqrt2<3.
\]

Here `lambda_0` is the original trivial-character kinetic coefficient,
not the physical transfer ground-state eigenvalue. Combining the
complete label inequality with the already justified physical
multiplier moment proves the claimed exponential moment.

## 4. Every positive integer moment

The two scalar ranges exhaust the original labels. They are used only
to prove a scalar majorant, not to delete a physical sector. Their
denominator bounds are exact on `beta>=4`:

\[
\begin{aligned}
13\beta-(4\beta+8l+4)&=8(\beta-l)+(\beta-4),\
13l-(4\beta+8l+4)&=4(l-\beta)+(l-4).
\end{aligned}
\]

Together with `l(l+2)=(l+1)^2-1`, the first line gives the stated
Gaussian maximum for `l<=beta`. The second line and `l+1<=5l/4`
give the stated exponential maximum for `l>=beta`. I checked both
stationary maxima and the constants `52<81`, `65/4<18`, including
the smallest allowed order `p=1`. The result holds at every positive
integer order, with no upper bound on that order and no label cutoff.

Multiplication by the complete exponential moment and positivity of
the original physical state give `3(9p sqrt(beta))^p`. The comparison
with the older moment constant is valid throughout this domain,
because `9 sqrt(beta)<5 beta` for `beta>=4`.

## 5. Full current and defect applications

The original contracted electric derivative and both adjoint orders
are controlled by the same two-bond complete Casimir argument as in
the input response theorem. The numerical consequences check exactly:

\[
2\cdot3\cdot9\cdot16=864,
\qquad
\frac{217\cdot288^2}{256}=70308,
\]

\[
3\cdot70308=210924,
\qquad
4\cdot210924=843696.
\]

The newly authored centered-response dependency supplies the all-label
logarithmic derivative bound and the exact scalar cancellation for
every original source word. The new order-32 physical moment therefore
gives the required order-16 kinetic mark, with all `3N^3` commuting
bond Casimirs retained. The scalar triangle inequality in their joint
positive measure is valid without commuting the state through sources.

The original complete local pair budget remains `2^28`, since `b=beta`.
The marked-source placement and count retain the numerator's kinetic
halves, all spatial multiplications, both source-density commutators,
both explicit electric reciprocal-beta derivatives and the complete
normalization derivative. Their price remains

\[
4N\left\|\tfrac12\partial_\beta
\log(K/\lambda_0^{3N^3})\right\|_{\rho,16}+13N^4.
\]

The full sink spatial sum adds `N^3`; both centered-difference
coefficients have total absolute value one. The stated complete
response bound follows, with all original spinor positions and both
readouts included. Its spatial constant term is correctly retained.

The complete integrated four-step Ward identity proves the defect
response with factor `2593/2592`. The explicit derivative of its cubic
coefficient and every other derivative remain. The original quadratic
determinants each have four differentiated products, giving
`4*2^28*2^28=2^58`. The exact Ward identity cancels the explicit mass
terms in the defect determinant before differentiation. These are
products of independent complete physical integrations.

## 6. Domain and limitations

The running-coupling substitutions in (31) are correct at fixed
positive `K_0` when `log N>=K_0`. They evaluate actual finite-regulator
estimates and substitute no ordered weak-coupling limit. The positive
mass endpoint is included. The vacuum comparison cannot be extended
to negative masses by the argument given, as the proof explicitly
states.

The quotient derivative still contains the actual `c_2` denominator.
Faithfulness gives strict positivity, not the quantitative size needed
for the endpoint source-shape comparison. The current upper bounds
and kinetic moments therefore supply no positive or negative Ward
numerator sign. The whole B08.3 tuning obligation remains open.

## 7. Independent replay and source pins

My separate program `review_positive_mass_casimir.py` passes **six
scientific algebra groups with 45 exact internal assertions**. It
checks arbitrary-order Riccati identities, comparison coefficients,
doubling and telescoping constants, the complete kinetic multiplier
normalization, both scalar moment maxima, the full current/defect
budget arithmetic and prescribed-coupling substitutions.

**Seven exact input source pins** and **one newly authored dependency
pin** are checked separately. Input files are matched to the declared
commit's Git tree, Git blobs, SHA-256 values and byte counts. The new
centered-response dependency is matched to its separately reviewed
hash; it is not counted as an input-commit file. None of these receipt
checks is added to the scientific check count.

The finite algebra checks supplement the complete physical argument
reviewed above. They do not substitute numerical samples for the
all-label inequalities, evaluate the interacting physical integral,
or establish marked-source pointwise positivity.

**Signed:** `/root/tuning_analysis`, ChatGPT, GPT-6 Astra Pro.
