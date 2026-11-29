# Full mass-cap Haar integrals for the signed Ward condition

Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), Wilson–Majorana B08.3. Li Botao, human operator. OpenAI Codex, calculation. Input `cd6cbb7a02ae01053dda05293f08af81f223b83f`. Take the original $3\mid N$, $N\ge36$, separation $t=N/3$, coupling $\beta=4\log N$, and the entire signed mass interval $|m|\le1/2592$. Write $V=N^3$ for the spatial volume. Use $P/Z_N^2$ and $\widehat\delta/Z_N^2$ for the normalized two-history Ward numerator and determinant.

There is a finite polynomial Haar integral on all original links for each of the six signed rows and the oriented vacuum. For fixed $A>24$ truncate each of the spatial and temporal layers as specified below at total Taylor degree $D=\lceil A V\log N\rceil$. A subscript $D$ means that the rows are divided by their own signed vacuum before forming the independent-history products. Then
$$
\limsup_{N\to\infty}\frac{1}{V\log N}
 \log\sup_m\frac{
 |P/Z_N^2-(P/Z_N^2)_D|
 +|\widehat\delta/Z_N^2-(\widehat\delta/Z_N^2)_D|}
 {c_2(N/3)^2}
 \le -[A\log(A/24)-A+24].                                      \tag{1}
$$
Here $c_2$ is the original complete separated current selfcorrelation. At $A=48$ the coefficient on the right is $24-48\log2<0$. For fixed $A$ the six approximating functions of the bare mass and their common vacuum require at most $\exp[O(N^3\log\log N)]$ exact arithmetic operations at sufficiently large $N$. Both independent histories retain every center sector, adjoint link and Majorana source term. Marginalizing normalized October gauge transitions recovers this same original input integral. Conditioning on a specified coarse output changes the integral. [Original Ward kernels](../b08_integrated_certificates_20261128/integrated_tuning/weighted_haar_sign_certificates.md) · [Recovered October kernel](OctoberObservedCurrent.lean)

## A single degree budget on each layer

A layer consists either of all $3V$ spatial faces in a time slice or all $3V$ temporal faces between adjacent slices. For $x_p=\operatorname{tr}_{\mathbf 2}U_p/2$, the half-trace of the fundamental plaquette, set $y=\beta\sum_{p\,\mathrm{in\ the\ layer}}(1+x_p)$. Its exact positive Wilson weight and its polynomial replacement are
$$
 e^{-6\beta V}e^y,\qquad
 e^{-6\beta V}\sum_{j=0}^{D}\frac{y^j}{j!}.
$$
Their ratio, polynomial over exact, is the probability that a Poisson variable of mean $y$ is at most $D$. Here $0\le y\le24 V\log N$. Exponential Markov with parameter $\log(A/24)$ bounds the relative loss on **every** gauge field by
$$
 p=\exp\{-[A\log(A/24)-A+24]V\log N\}.                         \tag{2}
$$
This extends the earlier positive expansion of individual spatial plaquettes to a budget on their sum, and to temporal layers. [Earlier spatial polynomial and finite transfer](../b08_signal/determinant/sources/physical_flux_current.md)

## Transfer comparison for signed rows

In the original potential-centered presentation $T=M_g K M_g$, $M_g=(vF_m^{\rm can})^{1/2}$ is the spatial Wilson and canonical fermion half-density, and $K$ is the temporal Wilson convolution. Replace only $v,K$ by the two layer polynomials. The new spatial half-density differs pointwise from $M_g$ by at most $p\|M_g\|$. The new temporal kernel is central and positive definite on the spatial link product group. Indeed a fundamental half-trace is a normalized character, positive definite by its matrix coefficient formula; sums with nonnegative coefficients, pointwise products and the positive Taylor coefficients preserve positive definiteness. The two operations preserve the vertex gauge projection. The original antiperiodic fermion seam is kept in the thermal trace.

Let $u=\|T\|_{\rm phys}$, the largest physical transfer eigenvalue, and let $\lambda_0$ be the probability Haar integral of one Wilson convolution link. The original physical Rayleigh quotient gives
$$
 u\ge \ell=e^{-100V}\lambda_0^{3V+3},\qquad Z_N=\operatorname{Tr}_{\rm phys}T^N\ge u^N .
$$
Restricting the one-link integral to a ball of quaternion chord radius $\beta^{-1/2}$ gives $\lambda_0\ge e^{-1/2}/(16\beta^{3/2})$: the ball has Haar probability at least its cubed radius divided by 16 and the Wilson exponent there is at least $-1/2$. Thus $\log(1/\ell)=O(V\log(2+\beta))$ uniformly in the mass. [Physical Rayleigh quotient](reviews/ordered_magnetic_norm.md) · [Haar ball estimate](reviews/ward_cover.md)

Evaluate each source as its original clover on its two time transitions, before the Haar integration by parts used to express an electric insertion as a derivative. The scalar weights multiply the original endpoint half-densities and the interior canonical ordered rows $cF_m^{\rm can}$ and $F_m^{\rm can}c^\dagger$. The temporal clover remains the same bounded polynomial in its four links on either side of the insertion. The sum of absolute bounds before cancellations is at most a constant times $V e^{80V}$, from two exterior half-densities, the interior density, bounded spin and color coefficients, and the spatial sum. This applies to each electric or magnetic subset, to their original linear combinations in $S_0,T_0,\chi$, and at both times of the centered difference. Replacing scalar kernel factors reduces their magnitudes, and the triangle inequality applied to the product change costs at most the number of scalar factors times $p$. The fixed spin traces and sums may be included in these bounds. The canonical Fock space has dimension $2^{6V}$ and the boundary Haar measures have mass one. Hence $H=e^{200V}$ bounds the Hilbert–Schmidt norms of the ordinary and two-step marked kernels and their replacements. It also bounds their differences divided by $p$, termwise with the fixed readout coefficients absorbed in $H$. The spatial normalization $1/V$ can be left outside. The bound uses the gauge projector on the full row and preserves intermediate charged states. [Complete original kernel and absolute row bounds, §§2,6](../b08_complete_current_energy_20261128/integrated/complete_current_short_time_lower_bound.md) · [Original two-step insertion](../b08_complete_current_energy_20261128/integrated/sources/full_physical_chi_faithfulness.md)

Write $b=1+Hp/\ell$. Ordinary factors on physical states have operator norm at most $ub$. For two separated marks, reserve the two mark factors in Hilbert–Schmidt norm in each cyclic trace. Replacing one ordinary factor uses its operator norm difference $Hp$. Replacing one mark uses its Hilbert–Schmidt difference $Hp$. There are $N-4$ ordinary transfers and two two-step marks. After division by $Z_N$, any original raw pair trace has magnitude at most $H^2/\ell^4$ and its absolute change is at most
$$
 \left(2H^2 p/\ell^4+N H^3p/\ell^5\right)b^N .                 \tag{3}
$$
For the partition change, keep the changed ordinary factor and one other factor in Hilbert–Schmidt norm and every remaining factor in operator norm. Then
$$
 |Z_{N,D}/Z_N-1|\le N H^2p\, b^N/\ell^2 .                       \tag{4}
$$
At fixed $A>24$ the right side tends to zero; in particular the retained oriented vacuum is eventually positive. Dividing changed traces by their own vacuum uses (3), (4), and $H^2/\ell^4$ for the original row. Each product of the resulting normalized rows is telescoped on the two independent histories. All losses beyond $p$ have logarithm $O(V\log(2+\beta))=o(V\log N)$. Finally the [reviewed full-cap floor](sharper_current_window.md) costs at most $84$ in units of $N\log N$ for $c_2(t)^{-2}$. This proves (1).

## Exact contraction over the full gauge group

In the path integral the two spatial square roots at a time slice multiply back to the polynomial spatial weight. The ungauge-fixed temporal face uses the original temporal links with their product Haar measures. The common scalar $e^{-6\beta V}$ per layer cancels between each row and its vacuum. The remaining polynomial in $\beta,m$ has coefficients computed by the original oriented Berezin integral and normalized quaternion Haar moments. The original temporal minus sign remains in the Grassmann hopping matrix. In particular the same finite calculation gives the whole mass polynomial for the numerator and determinant before their common normalization. [Existing exact Haar and Berezin implementation](../b08_physical_conditioning_20261128/conditioning_checks/verify_exact_conditioning_engine.py)

Sweep across time, keeping the initial slice at the periodic seam. A bare Wilson and hopping factor involves at most two consecutive slices. Expand each of the polynomially many clover placements at its specified slices; the centered time differences use the original shifts. Only a bounded number of adjacent slices and seam variables remain live before each integration. A live layer contains $O(V)$ real quaternion coordinates and $O(V)$ Grassmann variables. Across the live boundary the gauge degree is $O(D+V)$: only a bounded number of layer polynomials touch either cut, each has degree at most $4D$, the hopping factors have bounded degree per link by Grassmann nilpotence, and each marked term contains only finitely many extra clovers. Integration of the interior cannot increase the degree in a surviving variable. For $k$ real variables and total degree $r$, the monomial count is $\binom{k+r}{k}$. Here it is $\exp[O(V\log(2+D/V))]$; the Grassmann basis adds only $\exp[O(V)]$. Each fixed slab can be multiplied densely, integrated by the exact one-link moment rule, and discarded at this same exponential order. The number of slices is $N$, and the coefficient degrees in $\beta$ and $m$ are at most $2ND$ and $6N^4$ per history. These polynomial costs preserve the asserted operation count. It is an arithmetic bound, not a wall-clock measurement.

For a fixed cutoff with the right side of (4) below one, (3) and (4) give a computable error before division by any Ward determinant. A finite polynomial determinant separated from zero by more than its error certifies the physical determinant sign. A sequence with determinant magnitude at least $c_2(t)^2 e^{-aV\log N}$ for some $a<A\log(A/24)-A+24$ and retained $N P/\widehat\delta\to0$ gives the same physical residual limit by (1). A sign or admissible mass on the full family still requires this additional estimate. [Independent finite Haar sign tests and forest comparison](reviews/finite_haar_ward_review.md)

## Explicit absolute precision at every admitted cutoff

Let $L=\lceil\log_2 N\rceil$ and $D=512VL$. For the original two independently normalized Ward products one has, simultaneously on the entire mass cap,
$$
 |P/Z_N^2-(P/Z_N^2)_D|+
 |\widehat\delta/Z_N^2-(\widehat\delta/Z_N^2)_D|\le 2^{-730VL}.       \tag{5}
$$
At $N=36$, $V=46656$, $L=6$, $D=143327232$, and the right side is $2^{-204353280}$. This is a finite error estimate for evaluating those integrals; their signed values at $N=36$ have yet to be obtained.

Indeed choosing the exponential moment at $\log 8$ bounds the loss by $8^{-D}\exp(168V\log N)\le2^{-1368VL}$. Since $L\ge6$, $e^{200V}\le2^{50VL}$. The ball bound gives $\lambda_0\ge1/(256L^{3/2})\ge2^{-2L}$: at $L=6$, $256^2 6^3\le2^{24}$, and increasing $L$ multiplies the right side of $256^2 L^3\le2^{4L}$ by 16. Thus $\ell^{-1}\le2^{150V+2L(3V+3)}\le2^{32VL}$. In (3) and (4) use $N\le2^{VL}$ and $b^N\le\exp(NHp/\ell)\le2$. Measured in powers of $2^{VL}$, the vacuum relative change is at most $2^{166VL}p$ and the raw trace change in units of $Z_N$ is at most $2^{313VL}p$. The untruncated normalized row has magnitude at most $2^{228VL}$. Division by the retained vacuum therefore gives a normalized row error at most $2^{396VL}p$, and both individual row magnitudes are at most $2^{229VL}$. Telescoping the four ordered products bounds the left of (5) by $2^{628VL}p\le2^{-730VL}$. Taking $D$ larger by $k$ gains $3k$ more bits in the bound using the same moment. [Exact integer replay](check_layer_precision.py)

## Observations of both complete October histories

For arbitrary observations there is a second choice of polynomial. In **each history separately** use one global Taylor degree $\lceil96N^4\log N\rceil$ for all $6N^4$ plaquettes together. The common exponential prefactor is now $e^{-12\beta N^4}$. The Poisson mean is at most $48N^4\log N$, so the relative loss is at most
$$
 \exp[-(96\log2-48)N^4\log N] .                                     \tag{6}
$$
This statement holds pointwise before integration over any links. For a vacuum or original Berezin readout let its signed fine measure include the original Wilson weight and its full ordered coefficient, divided by the original $Z_N$. Use the global polynomial and its own signed vacuum for the replacement. The absolute values of the oriented Pfaffian and every required complementary Pfaffian are bounded by $\exp(CN^4)$, by the exterior-power bound for the uniformly bounded original Wilson matrix. The finite source translates and spin contractions add only a polynomial. Since $Z_N\ge\ell^N$ and the original scalar Wilson factors are at most one, the logarithm of each original total variation is $O(N^4\log(2+\beta))$. The vacuum relative change and each raw row variation error in units of $Z_N$ are bounded by (6) times this subleading factor in exponential form. Division by the changed signed vacuum preserves the rate. [Original signed coefficient bounds](ward_gram.md)

Lift each of these signed measures along any finite history of the published October transition probabilities, retaining the actual shared site tags in each transition. With the fine field retained, integration of the nonnegative transition probabilities gives exactly the original variation norm of the signed difference. Any measurable observation of the joint history contracts that norm, by the triangle inequality. For two independent histories subtract their product measures in the original order; each term is a one-history error times an original or a replacement variation norm. After division by the **unconditional** $c_2(N/3)^2$, the upper rate for either observed signed Ward measure is still $48-96\log2$ in units of $N^4\log N$. The estimate is uniform over the mass cap, the number of admitted steps, and every measurable joint test bounded in magnitude by one. A conditional ratio divided by its own signed observation mass requires a lower bound for that mass. The original predictors, branch choices and tag laws can be nonpolynomial. Exact finite Haar contraction above concerns the unobserved Ward products.

The [October product lemma](OctoberIndependentWard.lean) gives the one-step variation bound for the two separately pushed signed real rows. Iteration and the joint-history assertion above use the normalized kernels. [Clean-source and release build](independent_ward_receipt.json) · [Independent review of the layer and history estimates](reviews/full_cap_layer_haar_review.md)
