# Complete normalized coupling marks with inverse-coupling bounds

27 November 2026, Asia/Shanghai. Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, /root.  
Task: Issue149 / cliff40-15, original Wilson B08 under Issue104.  
Scientific parent: 85a71d868a5a6b88578bade39c07d9ea1f82cf40, PR166.  
Inspected main: d752d60d42443378ada25f04e6d5d80e5b13b9bc.

The actual canonical 81-path kernel has complete normalized coupling
responses bounded by inverse powers of its real coupling, uniformly over
every real compact input field, including vanishing averaging matrices.
The same one-link result applies to the original October noise law with
its fixed penalty; every original tag remains in that separate kernel.
All orders are controlled by local alternating-difference sums of the
complete downstream source function, rather than an explicit power of
the total number of output links.

The earlier canonical transport theorem gave a coupling-independent first
price and an explicitly extensive higher-order analytic disk. The result
here improves both statements. It controls the actual normalized kernels;
the required uniform downstream source oscillations and the physical
critical trajectory are still separate estimates. No physical spectral
gap or exponential physical clustering is assumed.

## 1. Original kernels and full coefficient space

Keep the exact law and notation of the
[canonical transport theorem](sources/canonical_kernel_transport.md):

\[
K_\beta(\bar U\mid U)
=\prod_e
\frac{\exp[\beta Y_e]}{\int_{SU(2)}
 \exp[\beta\operatorname{Tr}(V^{-1}M_e(U))/2]\,dH(V)},
\qquad
Y_e=\frac12\operatorname{Tr}(\bar U_e^{-1}M_e(U)).
\tag{1}
\]

The [original averaged block](sources/averaged_compact_block.md) retains
all 81 transports in each M_e. Their real convex average is a quaternion
matrix, with M_e dagger M_e equal to its squared operator norm times the
identity and norm at most one. We use the entire original normalized
denominator, including its fine-field dependence.

The notation T_beta F means integration of the entire downstream F
against (1). As in the imported theorem, F takes values in its full
absolute Grassmann/source coefficient space with the prescribed radii,
or in any Banach space. Every source degree, spinor/color coordinate,
contact and scalar coefficient remains. The symbols osc_e F and
osc_{e,b} F have their original one-coordinate and two-coordinate
alternating-difference definitions.

Whenever parameter derivatives of F occur, assume they have local
integrable domination in that complete Banach coefficient norm, so they
may be differentiated under the finite compact integral. Continuous
derivatives bounded on the compact gauge domain satisfy this condition.
This is a finite-regulator differentiation hypothesis; no volume-uniform
dominating norm is inferred from it.

For a nonempty finite set E' of output bonds, osc_{E'} F below means the
norm supremum of the full alternating sum over all 2 to the power |E'|
independent replacements of those coordinates. This extends the same
definition to higher mixed differences; it does not remove any coordinate.
All sums over E' are over subsets of the original output-bond set.

The original October kernel is instead the full tag mixture in the
[complete coarse transport theorem](sources/full_coarse_transport.md).
For each fixed tag its independent noises have law

\[
\frac{\exp[-\beta\,\mathrm{penalty}\,
 (1-\operatorname{ReTr}v/2)]}
 {\mathrm{penaltyZ}(\beta)}\,dH(v).
\tag{2}
\]

Its likelihoods and predictions are independent of beta when the
original KernelChoices are fixed. Equation (2) is precisely the
one-link law in (1) with M=penalty times the identity: the scalar
exponential cancels from its normalization. The complete canonical and
October laws are not otherwise identified.

## 2. Exact full-Haar moments and centered variance

First fix any real quaternion matrix M and beta positive. If M=0, the
one-link law is Haar and every coupling derivative vanishes. Otherwise
M divided by its norm belongs to SU(2). A full Haar translation and the
exact SU(2) angular integral give the marginal of the original Y:

\[
\frac{
 (\|M\|^2-Y^2)^{1/2}e^{\beta Y}\,dY}
 {\int_{-\|M\|}^{\|M\|}
  (\|M\|^2-Y^2)^{1/2}e^{\beta Y}\,dY},
\qquad -\|M\|<Y<\|M\|.
\tag{3}
\]

Only the scalar score moments are evaluated using (3). The arbitrary
downstream source F keeps its full group-coordinate dependence.

For each integer q at least one, integrate the derivative of
(\|M\|-Y)^q(\|M\|^2-Y^2)^(1/2) exp(beta Y) over the complete interval.
Both boundary values vanish. The remaining endpoint singularity has
power minus one half and is integrable. Thus

\[
\begin{aligned}
\beta\,\mathbb E(\|M\|-Y)^q
={}&\left(q+\frac12\right)
       \mathbb E(\|M\|-Y)^{q-1}\\
&-\frac12\mathbb E
 \frac{(\|M\|-Y)^q}{\|M\|+Y}.
\end{aligned}
\tag{4}
\]

Every subtracted term is nonnegative. Iteration proves the complete
moment bound

\[
\boxed{
\mathbb E(\|M\|-Y)^q
\le\beta^{-q}\prod_{r=0}^{q-1}\left(\frac32+r\right).
}
\tag{5}
\]

The empty product at q=0 is one. No lower bound on the averaging norm
or on the October penalty enters (5).

At q=1, differentiate the equality in (4), keeping the normalized
expectation. This gives

\[
\mathbb E(\|M\|-Y)-\beta\operatorname{Var}(Y)
=-\operatorname{Cov}\left(
Y,\frac{\|M\|-Y}{2(\|M\|+Y)}
\right)\ge0.
\tag{6}
\]

The sign follows from the two-copy covariance identity. Its exact
pointwise product is

\[
(Y-Y')
\left[
\frac{\|M\|-Y}{2(\|M\|+Y)}
-\frac{\|M\|-Y'}{2(\|M\|+Y')}
\right]
=-\frac{\|M\|(Y-Y')^2}
 {(\|M\|+Y)(\|M\|+Y')}\le0.
\tag{7}
\]

Equations (4) and (6) prove the uniform centered estimate

\[
\boxed{\beta^2\operatorname{Var}(Y)\le\frac32.}
\tag{8}
\]

All estimates include arbitrarily small nonzero M. The M=0 statement
is the exact constant-kernel case, so no choice of a differentiable
polar frame near zero is needed.

## 3. Complete first and second coupling marks

For the one-link probability measure nu_beta,M of (1), its normalized
first two derivatives are exactly

\[
\partial_\beta d\nu_{\beta,M}
=(Y-\mathbb EY)\,d\nu_{\beta,M},
\tag{9}
\]
\[
\partial_\beta^2d\nu_{\beta,M}
=\left[(Y-\mathbb EY)^2-\operatorname{Var}(Y)\right]
  d\nu_{\beta,M}.
\tag{10}
\]

Both signed measures have total mass zero. Their total variations obey

\[
\|\partial_\beta\nu_{\beta,M}\|_{\rm TV}
\le\frac{\sqrt{3/2}}{\beta},
\qquad
\|\partial_\beta^2\nu_{\beta,M}\|_{\rm TV}
\le\frac3{\beta^2}.
\tag{11}
\]

The first estimate is Cauchy–Schwarz and (8); the second follows by
retaining both terms of (10) before taking their absolute values.

For a real signed measure of mass zero, the positive and negative
variations have the same mass, half the total variation. Integration
of a Banach-valued F is therefore bounded by that half variation
times the diameter of F. For products of such signed measures,
retain the complete alternating difference in all marked coordinates.
Equations (9)–(11) consequently give

\[
\boxed{
\|\partial_\beta T_\beta F-T_\beta\partial_\beta F\|
\le\frac{\sqrt{3/8}}{\beta}
       \sum_e\operatorname{osc}_eF.
}
\tag{12}
\]

The complete second derivative, with both moving-source terms retained,
satisfies

\[
\boxed{\begin{aligned}
&\|\partial_\beta^2T_\beta F-T_\beta\partial_\beta^2F\|\\
&\le\frac{\sqrt{3/2}}{\beta}
             \sum_e\operatorname{osc}_e\partial_\beta F
 +\frac3{2\beta^2}\sum_e\operatorname{osc}_eF\\
&\quad+\frac3{8\beta^2}
      \sum_{e\ne b}\operatorname{osc}_{e,b}F .
\end{aligned}}
\tag{13}
\]

The last sum is ordered. Indeed a same-link second derivative has
half variation at most 3/(2 beta squared). Two distinct first
derivatives have the product of their half variations at most
3/(8 beta squared). The product rule contains every ordered
distinct-link pair. There is no omitted normalized contact.

These inequalities hold for the actual canonical law at every fixed
real compact input. They also hold for the separate October law:
condition on every original tag, use its complete independent noise
product, and average with its beta-independent likelihood. Right
translations of the output links preserve the oscillation suprema.
No tag or branch is discarded.

All original mass marks act on F at fixed original gauge fields,
since neither (1) nor (2) has a bare-mass dependence. Thus (12)–(13)
hold with F replaced by any of its admitted complete mass derivatives.
Derivatives of a parameter-dependent input field or of KernelChoices
require their additional chain-rule terms and are not included silently.

## 4. Every higher mark with local subset sums

For a complex increment z, the normalized one-link density ratio is

\[
\frac{d\nu_{\beta+z,M}}{d\nu_{\beta,M}}
=\frac{e^{-z(\|M\|-Y)}}
 {\mathbb E e^{-z(\|M\|-Y)}}.
\tag{14}
\]

Using (5), absolute convergence on |z| less than beta gives

\[
\mathbb E e^{|z|(\|M\|-Y)}
\le\sum_{q\ge0}\frac{(|z|/\beta)^q}{q!}
                 \prod_{r=0}^{q-1}\left(\frac32+r\right)
=(1-|z|/\beta)^{-3/2}.
\tag{15}
\]

At |z| at most beta/8, the right side is at most
(8/7)^(3/2), strictly less than 4/3 since 4608<5488.
The denominator modulus in (14) is at least
2 minus that expectation, hence greater than 2/3. Its normalized
complex measure has total variation less than two. Cauchy's formula
therefore proves, for every q at least one,

\[
\|\partial_\beta^q\nu_{\beta,M}\|_{\rm TV}
\le2q!\left(\frac8\beta\right)^q.
\tag{16}
\]

This disk is independent of the number of coarse bonds. At a real
center the derivative is a real signed measure of mass zero, so its
half variation is at most q!(8/beta)^q.

Apply the exact product rule to every original link. For a given
nonempty marked set E', the number of positive assignments of j
ordered derivative units to its |E'| links, after the local factorials
have cancelled the multinomial denominator, is
binomial(j-1,|E'|-1). The full alternating difference, not the
supremum norm of F, then gives

\[
\boxed{\begin{aligned}
&\|\partial_m^p\partial_\beta^qT_\beta F
             -T_\beta\partial_m^p\partial_\beta^qF\|\\
&\le\sum_{j=1}^{q}\binom qj j!\left(\frac8\beta\right)^j
 \sum_{\substack{E'\ne\varnothing\\|E'|\le j}}
       \binom{j-1}{|E'|-1}
       \operatorname{osc}_{E'}
          (\partial_m^p\partial_\beta^{q-j}F).
\end{aligned}}
\tag{17}
\]

All subsets in (17) are retained. It applies to any finite output
volume and every p,q with the full dominated source derivatives just stated.
There is no explicit volume factor or volume-dependent analytic
radius in its coefficients. Its actual oscillation sums can still
grow with volume; their uniform summability is not asserted here.
For q=1,2, equations (12)–(13) give sharper constants.

## 5. Changed fine inputs and both complete coarse copies

For the canonical law, retain the exact changed-link set E of the
parent proof, with |E| at most 16 times the number of changed fine
links. Outside E couple the two outputs identically. On E use the
two original normalized factors independently, including their
different input-dependent averaging norms.

Differentiating this full coupling retains two scores on an affected
bond and one common score on an unaffected bond. Applying (12)
conditionally gives the improved original marked comparison

\[
\boxed{\begin{aligned}
&\|\partial_\beta[
 T_\beta F(U)-T_\beta F(\widetilde U)]\|\\
&\le\sum_{e\in E}\operatorname{osc}_e\partial_\beta F
 +\frac{\sqrt{3/2}}{\beta}
      \sum_{e\in E}\operatorname{osc}_eF\\
&\quad+\frac{\sqrt{3/8}}{\beta}
       \sum_{b\notin E}\sum_{e\in E}
                    \operatorname{osc}_{b,e}F.
\end{aligned}}
\tag{18}
\]

For the October coupling, its original tag construction and common
noise give the same inequality with the parent's larger geometric
set E. On an affected bond a common noise changes both source
values, so its diameter is at most twice osc_e F; this is the same
coefficient as the two independent canonical scores. On an
unaffected bond the mixed-difference bound is unchanged.

When the repaired fine input also changes the source function, the
entire exact split remains

\[
\begin{aligned}
T_\beta F_U(U)-T_\beta F_{\widetilde U}(\widetilde U)
={}&T_\beta(F_U-F_{\widetilde U})(U)\\
&+T_\beta F_{\widetilde U}(U)
 -T_\beta F_{\widetilde U}(\widetilde U).
\end{aligned}
\tag{19}
\]

Every derivative of the first term is retained with (12)–(17);
(18) estimates only the last difference. A changing Majorana
polynomial, source row, scalar factor or contact cannot be omitted.

The same proof applies to the disjoint union of the output bonds in
two independent coarse copies, keeping the complete function of
both copies. Their mixed mark terms occur in the ordered sum in
(13) and the complete subset sum in (17). It does not replace an
integral of a product in independent copies by a same-field product.
For successive conditional steps, each formula applies conditionally;
the complete later kernel and source derivatives are part of the
moving F terms. No independent-noise assertion across an interacting
history is needed or inferred.

## 6. Prescribed coupling and precise B08 boundary

If this step's coupling is the original prescribed bare coupling
beta_N=4 log(N)/K_0, the kernel-only first-response price in (12)
is exactly

\[
\frac{K_0}{4\log N}\sqrt{\frac38}
\sum_e\operatorname{osc}_eF.
\tag{20}
\]

The same-link and ordered distinct-link second-response prices in
(13) are respectively

\[
\frac{3K_0^2}{32(\log N)^2}\sum_e\operatorname{osc}_eF,
\qquad
\frac{3K_0^2}{128(\log N)^2}
       \sum_{e\ne b}\operatorname{osc}_{e,b}F.
\tag{21}
\]

This substitution does not identify a later running coupling with
the bare one. For the original fixed-output coordinate, where its
beta derivative is nonzero, the kernel-only part of

\[
\partial_m-
\frac{\partial_m\beta_0}{\partial_\beta\beta_0}\partial_\beta
\tag{22}
\]

has the price (12) times the absolute value of the displayed
coordinate ratio. The actual ratio, its domain, and every moving-source
derivative still need their own estimates. Original fixed-bare RC
and fixed-output RC-prime remain distinct.

After complete auxiliary Majorana saturation of an original fine
insertion, the parent theorem makes its auxiliary gauge dependence
constant. Its kernel-only responses in (12)–(18) are then exactly
zero. This does not eliminate the physical fine-action response,
the changing original insertion, or the two complete coarse
integrations of a generated source representation.

Thus this theorem supplies uniform local coupling prices for the
actual normalized kernels, including arbitrary rough compact input.
It does not supply the missing downstream oscillation sums at the
physical current signal scale, the interacting first-mark Gram,
critical-mass matching, endpoint signs, or trajectory-domain bounds.
No quantitative physical partition floor, source replacement, or
physical spectral-gap premise is introduced. B08 remains open;
accepted Wilson score remains 40.

## 7. Verification

Run python3 -I -B verify_normalized_coupling_response.py --check.
The verifier checks the exact Haar integration-by-parts identities,
all normalized score contacts through the declared orders, the
quaternion property of the complete 81-term average, rational
enclosures of full-Haar moments at finite positive coupling values,
all subset/multiplicity factors, and complete finite source-polynomial
product-kernel identities. The finite probability fixture checks
algebra, not a replacement for the continuous Haar law. Uniformity
in beta and all real compact inputs is proved analytically above.
Source bytes and Git identities are pinned. Distinct internal AI
review is required; no formal proof-assistant verification is claimed.
