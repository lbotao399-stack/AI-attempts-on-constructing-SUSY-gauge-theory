# Complete kernel comparison at the physical fluctuation scale

27 November 2026, Asia/Shanghai. Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_transport_closure`.  
Task: Issue149 / cliff40-15, original Wilson B08 under Issues104 and15.  
Scientific parent: `74550a0e38db543b07de0ee34fc4efd85aec0222`, PR166.  
Frozen B08 criterion: `b1ad828db63243a62941cc7416fe970710ffc654`.

## Result and scope

For the actual canonical eighty-one-path gauge kernel, the complete
likelihood-ratio second moment for a physical-scale change of the input
links is bounded by an exponential of the squared input displacement,
with a constant independent of the positive coupling and the volume.
This gives a comparison in the full source coefficient space using its
quadratic integral, instead of demanding its supremum over all coarse
fields. The estimate includes every normalized kernel denominator.
For identical later gauge kernels the cost does not increase with the
number of subsequent blocking steps. A genuinely changing sequence has
an explicit conditional product bound.

The real intake is stated below. The original physical fine action,
Majorana/source-factor change, and interacting current determinant are
not supplied by a gauge-kernel estimate. In particular the result does
not close B08 or change Wilson40. No physical mass gap, exponential
physical clustering, positive signed source density, or cutoff on source
degree is assumed. The auxiliary October kernel remains distinct.

## 1. Original law and exact real intake

Keep the notation of the [canonical transport theorem](sources/canonical_kernel_transport.md)
and [normalized coupling theorem](sources/normalized_coupling_response.md):

\[
 K_\beta(\bar U\mid U)=\prod_e\nu_{\beta,M_e(U)}(\bar U_e),
 \qquad
 d\nu_{\beta,M}(V)=
 \frac{e^{\beta\operatorname{Tr}(V^{-1}M)/2}}{Z(\beta M)}dH(V),
 \quad
 Z(\beta M)=\int_{SU(2)}e^{\beta\operatorname{Tr}(V^{-1}M)/2}dH(V).
 \tag{1}
\]

Here `dH` is normalized Haar measure. `M_e` is the original arithmetic
mean of all eighty-one path transports, with the exact paths in
[the averaged-block construction](sources/averaged_compact_block.md),
Section1. No polar replacement is made in (1). A real quaternion matrix
has operator norm equal to the Euclidean norm of its four real
quaternion coefficients. The notation `q` below denotes those four
coefficients of the integration variable `V`; the normalized Haar
integral is the entire unit three-sphere, not a restricted gauge field.

Write the physical input change in the original Pauli convention:

\[
 U'_\ell=\exp\!\left(\frac{ig}{2}A_\ell\mathbin{\cdot}\sigma\right)U_\ell,
 \qquad \beta=4/g^2,\qquad 0<g\le\frac12.
 \tag{2}
\]

The real three-component `A_ell` is just the specified logarithmic
increment of that link. All its components remain. Outside the links
being changed it is zero. Each occurrence of a fine link in a path is
counted, including reversed traversal and an occurrence subsequently
cancelled in the group word. Define the nonnegative path displacement

\[
 L_e=\frac1{81}\sum_{r\in\{0,1,2\}^4}
              \sum_{\text{occurrences of }\ell\text{ in }P(e,r)}|A_\ell|.
 \tag{3}
\]

This is a numerical bound, not a replacement of the path or the source.
The real intake for the comparison is

\[
 \|M_e(U)\|\ge\frac12\quad\hbox{on every affected bond},
 \qquad L_e\le\frac12.
 \tag{4}
\]

An unchanged bond needs no lower bound on its averaging matrix.
The elementary exact inequalities for unitary products give

\[
 \|U'_\ell-U_\ell\|\le\frac g2|A_\ell|,
 \qquad
 \|M_e(U')-M_e(U)\|\le\frac g2 L_e\le\frac18.
 \tag{5}
\]

The first follows from `2|sin(g|A_ell|/4)|<=g|A_ell|/2`.
The second telescopes every full path product before averaging.
Along the real quaternion segment

\[
 M_e(U)+s[M_e(U')-M_e(U)],\qquad 0\le s\le2,
 \tag{6}
\]

its norm is at least `1/2-2/8=1/4`. Segment (6) is used only to
calculate the normalization integral of (1); it need not be itself
an average of a new fine-link configuration. That integral is defined
for every real quaternion matrix. All path averages of the actual two
inputs remain the original ones.

## 2. The complete Haar covariance calculation

Fix a nonzero real quaternion matrix `M`, and set `rho=||M||` and
`kappa=beta rho` in this section only. A full Haar rotation aligns its
four-vector with one coordinate `t`. The scalar score has `Y=rho t`.
Its complete normalized marginal is

\[
 \frac{(1-t^2)^{1/2}e^{\kappa t}\,dt}
 {\displaystyle\int_{-1}^{1}(1-u^2)^{1/2}e^{\kappa u}\,du},
 \qquad -1<t<1.
 \tag{7}
\]

The arbitrary downstream source still depends on all group coordinates.
By reflection of `t`, its mean is nonnegative. Integrating the derivative
of `(1-t^2)^{3/2}e^{kappa t}` on the full interval gives

\[
 \kappa\,\mathbb E(1-t^2)=3\mathbb Et.
 \tag{8}
\]

The three remaining coordinates have identical second moments and zero
means by the rotations fixing the first axis. Their mixed covariances
and their covariance with `t` vanish by these same symmetries. Therefore,
for any real four-vector `v`, its exact score variance is

\[
 \operatorname{Var}(q\mathbin{\cdot}v)
 =|v|^2\frac{\mathbb Et}{\kappa}
  +\left(v\mathbin{\cdot}\frac{M}{\rho}\right)^2
     \left[\operatorname{Var}(t)-\frac{\mathbb Et}{\kappa}\right].
 \tag{9}
\]

The dot product uses the four real quaternion coefficients of `M` and
`v`. Formula(9) evaluates the full four-by-four covariance matrix; every
integration direction, physical field and source coefficient remains.
The previous [full-Haar proof](sources/normalized_coupling_response.md),
equations(4)--(8), gives

\[
 \operatorname{Var}(t)\le\frac{3}{2\kappa^2},
 \qquad 0\le\mathbb Et\le1.
 \tag{10}
\]

For completeness, its short derivation is

\[
 \beta\mathbb E(\rho-Y)
 =\frac32-\frac12\mathbb E\frac{\rho-Y}{\rho+Y}\le\frac32,
\]

\[
 \mathbb E(\rho-Y)-\beta\operatorname{Var}(Y)
 =-\operatorname{Cov}\!\left(Y,\frac{\rho-Y}{2(\rho+Y)}\right)\ge0.
 \tag{11}
\]

The last inequality follows by multiplying the differences of the
increasing first function and decreasing second function in two
independent copies. Endpoint singularities have exponent `-1/2` and
are integrable. Equations(9)--(11) prove, on `rho>=1/4, beta>=16`,

\[
 \boxed{\beta^2\operatorname{Var}(q\mathbin{\cdot}v)
          \le4\beta|v|^2.}
 \tag{12}
\]

Indeed the radial eigenvalue is at most `3/(2rho^2)<=24`, the other
three eigenvalues at most `beta/rho<=4beta`, and `24<=4beta`.
This uses the entire Haar covariance. It is uniform over the direction
of `M` and every real path in (6).

## 3. Exact likelihood second moment

For one bond put `M'=M_e(U')`, `M=M_e(U)`. The ratio of its two complete
normalized densities is

\[
 R_e(V)=\frac{Z(\beta M)}{Z(\beta M')}
           e^{\beta\operatorname{Tr}(V^{-1}(M'-M))/2}.
 \tag{13}
\]

No lower bound on either individual density is introduced. Direct
integration of the full Haar law yields

\[
 \mathbb E_{\nu_{\beta,M}}R_e=1,
 \qquad
 \mathbb E_{\nu_{\beta,M}}R_e^2
 =\frac{Z(\beta(2M'-M))Z(\beta M)}{Z(\beta M')^2}.
 \tag{14}
\]

To estimate this exact expression, use
`f(s)=log Z(beta[M+s(M'-M)])`. Differentiating its normalized integral,

\[
 f''(s)=\beta^2\operatorname{Var}_{\nu_{\beta,M+s(M'-M)}}
                     (q\mathbin{\cdot}(M'-M)).
 \tag{15}
\]

The complete second difference obeys

\[
 f(2)+f(0)-2f(1)
 =\int_0^1\!\int_0^1 f''(u+v)\,du\,dv
 \le4\beta\|M'-M\|^2\le4L_e^2.
 \tag{16}
\]

For all original output bonds the kernel is the product in (1).
Write `R=K_beta(bar U|U')/K_beta(bar U|U)`. Thus

\[
 \boxed{\mathbb E_{K_\beta(\cdot\mid U)}R^2
       \le\exp\!\left(4\sum_e L_e^2\right),
 \qquad
 \mathbb E_{K_\beta(\cdot\mid U)}(R-1)^2
       \le\exp\!\left(4\sum_e L_e^2\right)-1.}
 \tag{17}
\]

The sums run over every affected original coarse bond. Unaffected
factors cancel exactly, including at `M_e=0`. This is a full density
comparison at a real physical fluctuation scale; its coefficient is
independent of `g`, the number of unchanged links, and the volume.

## 4. Exact eighty-one-path incidence and a fine-link bound

Let `W_{e,ell}` be the number of traversals of a positive fine link
`ell` among the eighty-one paths for `e`, divided by81. Then (3) is
`L_e=sum_ell W_{e,ell}|A_ell|`. The arithmetic mean of each offset
coordinate is one, so the sum of all path lengths divided by81 is

\[
 \sum_\ell W_{e,\ell}
   =3+2\sum_{\nu=0}^{3}\frac{0+1+2}{3}=11.
 \tag{18}
\]

For the column count, write the lower endpoint of a fine link of
direction `nu` as its side-three cell root plus residue
`r in {0,1,2}^4`. Every occurrence in a root path requires all later
residues `r_j`, `j>nu`, to vanish. If also `r_nu<=1`, exactly
`(2-r_nu)3^(3-nu)` offsets read that link in each root path. There are
four outgoing and four incoming coarse paths with that root path.
The straight part in direction `nu` contributes exactly three
occurrences across the neighboring coarse origins. Hence

\[
 \sum_e81W_{e,\ell}
 =3+8(2-r_\nu)3^{3-\nu}
    \mathbf1_{\{r_\nu\le1,\ r_j=0\ (j>\nu)\}}
 \le435.
 \tag{19}
\]

This counts unreduced occurrences, so cancelling path edges cannot
invalidate an upper bound. Compatible periodic identifications are
handled with their actual traversal multiplicities. The theorem may
be used on every side length divisible by three and at least six,
including all original separated B08 periods.

Weighted Cauchy--Schwarz in each row, followed by (18)--(19), proves

\[
 \sum_e L_e^2
 \le 11\sum_{e,\ell}W_{e,\ell}|A_\ell|^2
 \le\frac{1595}{27}\sum_\ell|A_\ell|^2.
 \tag{20}
\]

Consequently (17) implies

\[
 \boxed{\mathbb E_{K_\beta(\cdot\mid U)}R^2
       \le\exp\!\left(\frac{6380}{27}
                           \sum_\ell|A_\ell|^2\right).}
 \tag{21}
\]

The sharper path sum (17) is retained where only a few of the original
paths meet a changed link. Neither form contains a terminal price
exponential in `beta`. A bounded displacement on `s` fine links gives
the explicit upper exponent `(6380/27)s sup_ell|A_ell|^2`.

## 5. Complete source coefficients and the changing fine factor

Let `F` take values in the full absolute Grassmann/source coefficient
space at its stated radii, exactly as in the imported transport theorem.
Every coefficient degree, scalar term, spinor/color coordinate, contact,
and retained variable is included in this norm. For such a function,
`||F||_{L^2(K)}` below means the square root of the integral of its
complete coefficient norm squared against the actual probability `K`.
At a finite regulator a continuous complete polynomial is integrable;
a volume-uniform bound on this norm is a separate estimate.

For any constant element `c` of that complete coefficient space,
Cauchy--Schwarz, the triangle inequality, and `E_K(R-1)=0` give

\[
 \boxed{\|T_\beta F(U')-T_\beta F(U)\|
 \le\left[e^{4\sum_eL_e^2}-1\right]^{1/2}
                         \|F-c\|_{L^2(K_\beta(\cdot\mid U))}.}
 \tag{22}
\]

One may take `c=T_beta F(U)`; this subtracts a constant in the
inequality, without changing the integrated source function. It makes
no positivity assumption on any source coefficient.

If the fine repair changes `F_U` itself, the full exact split gives

\[
\boxed{\begin{aligned}
 &\|T_\beta F_{U'}(U')-T_\beta F_U(U)\|\\
 &\le e^{2\sum_eL_e^2}
                \|F_{U'}-F_U\|_{L^2(K_\beta(\cdot\mid U))}\\
 &\quad+\left[e^{4\sum_eL_e^2}-1\right]^{1/2}
                \|F_U-c\|_{L^2(K_\beta(\cdot\mid U))}.
\end{aligned}} \tag{23}
\]

The first term contains the actual changing Majorana factor and
physical source rows. It cannot be omitted or replaced by its empty
coefficient. Equation(23) supplies a new precise interface for that
missing comparison in a quadratic source norm; it does not assert its
right side has already been bounded at the physical current signal.

## 6. Complete first coupling mark and all mass marks

This section differentiates beta holding both original input fields
`U,U'` fixed. The value of `g` in (2) specifies the size of that fixed
pair at the differentiation center. It is not varied while taking this
partial derivative. If a physical family moves `U'` as beta changes,
its extra input derivative is required in addition to this formula.

For a real quaternion segment `M(s)` and its fixed direction `v`,
write `Y=q dot M(s)` and `Y_v=q dot v` for this calculation. Exact
normalized differentiation gives

\[
 \partial_s d\nu=\beta(Y_v-\mathbb E Y_v)d\nu,
\]

\[
 \partial_\beta\partial_s d\nu=
 \left[(Y_v-\mathbb EY_v)
 +\beta\{(Y_v-\mathbb EY_v)(Y-\mathbb EY)
                  -\operatorname{Cov}(Y_v,Y)\}\right]d\nu.
 \tag{24}
\]

The scalar covariance in (24) is a normalization contact and is
retained. Using (10), (12) and Cauchy--Schwarz, their total variations
obey

\[
 \tfrac12\|\partial_s\nu\|_{\rm TV}
       \le\sqrt\beta |v|,
 \qquad
 \tfrac12\|\partial_\beta\partial_s\nu\|_{\rm TV}
       \le(1+\sqrt6)\frac{|v|}{\sqrt\beta}.
 \tag{25}
\]

For the actual segment `v=M_e(U')-M_e(U)`, (5) and `sqrt beta=2/g`
turn (25) into

\[
 \tfrac12\|\partial_s\nu_e\|_{\rm TV}\le L_e,
 \qquad
 \tfrac12\|\partial_\beta\partial_s\nu_e\|_{\rm TV}
          \le\frac{1+\sqrt6}{\beta}L_e.
 \tag{26}
\]

Every signed measure in (24) has total mass zero. Its integral of a
complete Banach-valued source is bounded by half its total variation
times that source's one-coordinate oscillation. Products of two such
signed measures use the entire two-coordinate alternating difference.
Differentiate the product of all original factors, integrate `s` from
zero to one, and use the previous coupling price
`||partial_beta nu_b||_TV/2<=sqrt(3/8)/beta`. This gives

\[
\boxed{\begin{aligned}
 &\|\partial_\beta[T_\beta F(U')-T_\beta F(U)]\|\\
 &\le\sum_e L_e\operatorname{osc}_e\partial_\beta F
 +\frac{1+\sqrt6}{\beta}\sum_eL_e\operatorname{osc}_eF\\
 &\quad+\frac{\sqrt{3/8}}{\beta}
       \sum_e\sum_{b\ne e}L_e\operatorname{osc}_{e,b}F.
\end{aligned}} \tag{27}
\]

Here `e` runs over all affected bonds and `b` over every other original
output bond, including another affected bond. Thus all normalized
cross marks remain. The actual oscillation sums need their own spatial
estimate. Each marked term contains its exact path-displacement bound and
has inverse-beta price; the older rough-input estimate has no such
small-displacement factor.

The chain term is also explicit for the particular physical family in
(2) with `U,A` fixed and `g(beta)=2/sqrt(beta)`. Direct differentiation
of its exact exponential gives

\[
 \frac{dU'_\ell}{d\beta}
 =-\frac{ig}{4\beta}(A_\ell\mathbin{\cdot}\sigma)U'_\ell,
 \qquad
 \left\|\frac{dM_e(U')}{d\beta}\right\|
 \le\frac{gL_e}{4\beta}.
 \tag{27a}
\]

Apply the first bound in (25) at `M_e(U')`. The additional kernel term
is at most

\[
 \frac1{2\beta}\sum_eL_e\operatorname{osc}_eF.
 \tag{27b}
\]

Consequently this explicitly moving-input version of (27) has
`(3/2+sqrt(6))/beta` instead of `(1+sqrt(6))/beta` in its second term.
The complete source function's own input derivative is still retained
separately. If the first input or the increments themselves move, their
additional original-link derivatives must also be included; (27a) is
not asserted for a different family.

All ordinary mass derivatives act on the complete `F` at fixed original
links, because (1) has no bare-mass dependence. Equations(22), (23), and
(27) consequently hold with `F` replaced by any of its admitted full
mass derivatives. The changing-function split (23) must also be
performed for (27). If `M`, kernel choices, the source radii, or the
original source rows depend on a changing parameter coordinate, all
of their chain-rule terms remain. No bound for a physical derivative
of the fine Wilson action follows from (27).

## 7. Every later gauge integration and two independent copies

Compare two complete gauge histories starting from `U` and `U'`.
Use (1) for the first step and exactly the same normalized gauge
transition laws thereafter, at their same parameters. They may depend
arbitrarily on the preceding retained gauge fields. With every
intermediate field left present, their Radon--Nikodym ratio is exactly

\[
 \frac{K_1(V_1\mid U')\prod_{j=2}^{k}K_j(V_j\mid V_{j-1})}
      {K_1(V_1\mid U )\prod_{j=2}^{k}K_j(V_j\mid V_{j-1})}
 =\frac{K_1(V_1\mid U')}{K_1(V_1\mid U)}.
 \tag{28}
\]

Repeated normalization integrates every later factor to one, so the
second moment of (28) is exactly its first-step second moment. This
requires no good-background intake at the later steps. For the marginal
of the final gauge field, its likelihood ratio is the conditional
expectation of (28) given that final field. Conditional Cauchy--Schwarz
therefore shows its second moment is no larger. Thus (17) and (22)--(23)
hold for the complete history function and for its final-gauge marginal,
with the same first-step cost and no depth multiplier.

Any complete Majorana polynomial and its original Gaussian blocks are
part of the Banach-valued downstream history function in this argument.
They are not claimed to be positive Markov kernels. Integrating them in
a different order retains their full coefficients and scalar factors.
The first term of (23) includes their entire initial-input change.
Parameter derivatives of later gauge kernels belong to the derivative
of the complete downstream function in (27); they have not disappeared.

For two **independent** physical coarse copies, use the product of their
two complete history laws. Their likelihood second moments multiply,
so the exponent in (17) is the sum of the two copies' path sums. The
function `F` may couple the copies through the original determinant
readout; no replacement by two insertions on a common coarse field is
made.

There is also a conditional version for genuinely different later
transition laws. Suppose, at each level, the comparison is of two
normalized conditional densities on the same retained history, and
its likelihood ratio has conditional second moment at most `exp(a_j)`
for **every** retained history of nonzero reference probability. Then
backward integration proves the full-history bound `exp(sum_j a_j)`:
integrate the last likelihood square first, bound it by its stated
uniform conditional constant, and repeat. Applying the physical-scale
formula at every such level requires its real intake there. This tower
statement supplies no proof of that intake on an actual generated
Wilson--Majorana trajectory.

## 8. What still has to be proved for B08

The new supplier replaces a small-input coarse-kernel comparison in a
supremum norm by the exact quadratic norm (22)--(23), with no
coupling-dependent exponential. The retained lattice, every path,
full compact integration, every source degree and both independent
coarse copies remain. Equations(24)--(27) keep the complete normalized
first coupling contact.

The first-step averaging bound in (4), the physical-scale change of
inputs, and the quadratic norm of the full fine-factor difference must
hold on the same portion of the actual physical integral before (23)
can control it. The fine-field complement has no auxiliary Bernoulli
factorization. The physical fine-action response, actual critical mass,
original current-determinant lower margin and endpoint signs are still
unproved. No physical partition lower bound is added to the Ward-ratio
criterion; that common partition cancels as before.

The [previous complete-saturation result](sources/full_coarse_transport.md),
Section4, is stronger for a fully saturated original insertion held at
fixed fine fields: the auxiliary dependence is constant and all
kernel-only changes are zero. The present result is for unsaturated or
history-dependent complete source factors before that cancellation,
and for their actual changing-input split. It is not a second proof
of B08 from an auxiliary-kernel estimate.

## 9. Reproduction

Run `python3 -I -B verify_physical_scale_kernel_comparison.py --check`.
The certificate verifies the complete traversal multiplicities on
period-six and period-nine four-dimensional tori; the exact residual
formula(19); normalized mixed-score identities with all contacts;
full-Haar Taylor coefficient identities behind (8)--(9); exact
likelihood second moments; the all-depth conditional contraction and
product-copy identities; and the full 4096 coefficients of an auxiliary
twelve-generator source polynomial with all degrees and signed
coefficients retained. The finite probability/source fixtures test their
exact algebra and are not Wilson-lattice simulations or replacements
for the continuous Haar proof in Sections2--3. The volume and coupling
uniformity follows from that proof and the path count in Section4.
All imported source blobs are pinned and rechecked. A distinct internal
AI review is required; no Lean or external human verification is claimed.
