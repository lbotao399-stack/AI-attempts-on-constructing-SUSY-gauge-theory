# Logarithmic bounds and deletion of small products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · adjoint overlap · U04–05, U14–16

## A local result on A

Use the [same finite law and scalar discrepancy](FLUCTUATIONS.md), with physical spacing $a>0$, even side $n$, $1\le\beta\le n^2$ and mass zero. For the crossed field, put $r=a^{-7}/(8(\beta+1))$. [contact_log](ContactLog.lean) proves for each fixed weight bound, uniformly in the ordinary polynomial, complex subtraction, site and all sufficiently large $n$,

$$
\begin{aligned}
\Pr_{\rm A}[\mathrm{defect}=0]&=0,\\
\mathbb E_{\rm A}\log\max(1,r/|\mathrm{defect}|)&\le C,\\
s\Pr_{\rm A}[|\mathrm{defect}|\le r e^{-s}]&\le C\qquad(s>0).
\end{aligned}
$$

The first line is a zero **weighted integral**. In particular it justifies the value assigned on the zero fibre in the second line. The integrability proof is explicit. [BulkMean](BulkMean.lean) applies the exponential tangent inequality and the lower vacuum bound. [OneLoss](OneLoss.lean) divides the sum over translates by $n^4$ using invariance of the massless A density. [ZeroCost](ZeroCost.lean) takes the cutoff in the logarithm equal to $r e^{-s}$, then bounds the zero fibre for every $s$. [LogLimit](LogLimit.lean) uses Fatou's lemma. No inverse moment of a single site under the normalized interacting law is assumed.

## A common event on both spin structures

For A use the original plaquette. For P use the plaquette at the embedded site on the doubled magnetic cover. Write $t_x$ for its real fundamental trace in directions $0,1$ and $V=n^4$. Here $r=1/(2(\beta+1))$. For arbitrary prescribed complex offsets $z_x$, [rejected](PhysicalThin.lean) is the event

$$
\prod_{x\ \mathrm{lattice\ sites}}
\min(r,|4-t_x^2-z_x|)\le (r e^{-L})^V .
$$

[SquareTrace](SquareTrace.lean) proves the equality to the squared trace of the periodicized links, including the central minus sign at a double crossing. [FaceFamily](FaceFamily.lean) uses the two alternating fields. Their readings differ by at least $1/(\beta+1)$, even in an arbitrary common gauge frame.

For any $q,H>0$, [common_product](ProductLaw.lean) gives a common $L\ge1$. If an integrable real insertion $W$ satisfies $W\le H^V$ times the bare gauge density, its integral on the event is at most $q^V$ times the original massless vacuum integral, on all sufficiently large allowed sides. One can apply this to an absolute insertion. The same comparison holds with the undivided positive pair [Marked.total](Density.lean) as the divisor for each nonzero nonnegative separated profile pair on P. In the latter case the cutoff threshold may depend on the profiles, the period must cover twice their test box, and the physical factor $(Za)^2$ is outside the comparison. Offsets may depend on the cutoff and test but are fixed before drawing the field. No union over offsets is taken.

For $q=1/2$, $H=2$, [physical_tests](PhysicalThin.lean) applies one $L$ to both assertions.

* On A the fixed-power zero-free disk at a fixed period is equivalent to the [sparse absolute word bound](ReducedDisk.lean) off the event. Even word-dependent offsets are allowed. [WordFloor](WordFloor.lean) controls the absolute insertion including repeated slots and saturation. [contact_disk](ContactLog.lean) also permits the dimension-seven discrepancy in place of the face, with the corresponding scale and translated local counterterms.
* On P the remaining vacuum is eventually positive. The selectable magnetic signal and the eventual bounds for every separated complex pair are respectively equivalent to the retained lower and upper tests of [Preserved](Outside.lean). [FluxLoss](FluxLoss.lean) controls every separation by comparison at one fixed smaller scale. [ThinSignal](ThinSignal.lean) uses the unmodified order of cutoff and period quantifiers.

## Calculation for a general local function

Let $d$ be the curve degree parameter and $m$ the support radius in [localFamily](BulkLog.lean). Each continuous local function must have magnitude at least $r$ at some trial in every frame, with pre-frame links within $2/\sqrt{\beta+1}$ of the identity. The trial may depend on the frame. For each site apply its function to the links translated by that site. On P first insert the seams. Write $F_x$ for the resulting value.

1. With $J=KM$ trial points, [stride_few](StridePrice.lean) bounds the number below the interpolation threshold by $2dM$. Within each residue modulo $M$ the spacings cost $K$ in place of $J$. Taking $K=4^j$ and using the exponent $1/(4d+1)$ gives the summable layers in [LayerPrice](LayerPrice.lean) and [LogPrice](LogPrice.lean). [InverseBlock](InverseBlock.lean) iterates the finite average on each link. The number of points is allowed to depend on the positive truncation $\eta$.
2. [LogSample](LogSample.lean) charges the moving frame to the local action. [SeamDeficit](SeamDeficit.lean) gives the one-sided increase of at most $2n^2$ for the total deficit after periodicization. Only one plane at at most $n^2$ sites enters this estimate. By [PatchCharge](PatchCharge.lean) the full penalty is at most $V+\beta\,\mathrm{deficit}/2$.
3. Average disjoint packings over translations and use convexity before link integration. [BulkLog](BulkLog.lean) gives, with $B$ independent of $\eta,r,n,\beta$ and the local coefficients,

$$
\begin{aligned}
&\int \exp\left[
 \mathrm{fraction}(d,m)
 \sum_{x\ \mathrm{lattice\ sites}}
 \log\max\left(1,\frac{r}{\max(\eta,|F_x|)}\right)
 \right]\mathrm{bare}(\beta,U)\,dU\\
&\qquad\le e^{6\beta V}(\sqrt{\beta+1})^{-(9V+3)}B^V,\\
&\mathrm{fraction}(d,m)=
\frac{1}{(4d+1)\bigl((\mathrm{capacity}(m)+\mathrm{capacity}(8m+1))^2+1\bigr)},\\
&\mathrm{capacity}(m)=4(2m+1)^4 .
\end{aligned}
$$

4. Set $\eta=r e^{-VL}$. A single factor below $\eta$ already costs $VL$. Otherwise [the product identity](PatchProduct.lean) gives the same bound on the event, including equality. The preceding right side acquires the factor $\exp(-\mathrm{fraction}(d,m)VL)$. [ProductMass](ProductMass.lean) and the [vacuum and pair floors](VOLUME.md) give the stated comparison.

This event controls a product of local measurements. It supplies neither the remaining sparse-word estimate nor a uniform positive magnetic ratio. A bound on one factor at every site would be stronger and is not used.
