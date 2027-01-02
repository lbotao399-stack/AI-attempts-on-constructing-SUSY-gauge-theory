# Magnetic translations and local plaquette bounds

## The crossing

Take a displacement $d$ with four integer components on the side $n$ torus. For a site $x$ write $x+d$ for the translated site. The wrap counts $\mathrm{turns}(d,x)$ of the displacement and $\mathrm{wind}(x,i)$ of the forward step in direction $i$ obey [turn_step](FluxWrap.lean). With $\mathrm{advance}(x,i)$ the next site,

$$
\mathrm{turns}(d,\mathrm{advance}(x,i))=
\mathrm{turns}(d,x)+\mathrm{wind}(x+d,i)-\mathrm{wind}(x,i).
$$

The two flux directions are 0 and 1. [FluxSheet](FluxSheet.lean) uses the integer

$$
\mathrm{sheet}(d,x,i)=
\mathrm{wind}(x,i)_0\,\mathrm{turns}(d,x)_1-
\mathrm{turns}(d,x)_0\,\mathrm{wind}(x+d,i)_1 .
$$

For distinct $i,j$ its oriented sum on the square is the original crossing exponent
$\mathrm{wind}(x,i)_0\mathrm{wind}(x,j)_1-
\mathrm{wind}(x,j)_0\mathrm{wind}(x,i)_1$
minus the translated exponent. [move_seam](FluxTransport.lean) multiplies the translated seam link by the central sign raised to this integer on the link. The change of variables preserves Haar measure. The four signs cancel the change of crossing in [move_cover](FluxSquare.lean). The covered plaquette and the full gauge density therefore translate exactly.

The adjoint action removes the link sign. [FluxOperator](FluxOperator.lean) carries the Wilson operator, the full polarity series and the massive Majorana matrix by the same permutation of slots. For even $n$, evaluate the Berezin change of variables on the unit word at mass one. The source and target matrices both equal the charge matrix, and the integral in the prescribed orientation is one. Thus the Jacobian is one. [move_full](FluxBerezin.lean) holds for arbitrary real coupling and mass and every configuration-dependent word. In particular [marks_move](FluxEdge.lean) retains the constant subtraction in each bilinear.

## Physical pair

Use the auxiliary side $n$, the original scalar $Z$ and spacing $a$. For separated test functions $f,g$, [periodize](FluxConvolution.lean) sums their values on all 16 copies of a site in the doubled cover. Once the physical side covers twice the test box, [convolution](FluxConvolution.lean) gives the pair as

$$
\sum_{\substack{z\\\text{torus displacements}}}
\left(
\sum_{\substack{x\\\text{base sites}}}
\mathrm{periodize}(f,x)\,\mathrm{periodize}(g,z+x)
\right)
\mathrm{siteWeight}(0,z).
$$

The weight includes $(Za)^2$ and the magnetic vacuum divisor. For the undivided integral of the two marked sites, [edge_displacement](FluxRadius.lean) gives $\mathrm{edge}(\beta,x,y)=\mathrm{edge}(\beta,0,y-x)$. With the torus distance $\mathrm{radius}$ used in [the tail](FluxRadius.lean),

$$
\mathrm{undividedTail}(\beta,r)
=n^4\!
\sum_{\substack{z\ \text{torus displacements}\\r\le\mathrm{radius}(0,z)}}
\mathrm{edge}(\beta,0,z).
$$

[fixed_signal and fixed_bound](FluxTests.lean) apply this row at the original normalization. The lower test needs some fixed $r>0$ on common cutoff rectangles. The upper test needs every $r>0$, eventually in period and then eventually in cutoff.

## The cost of a local exclusion

For a finite set $s$ of base sites let $\mathrm{window}$ be the sum of the six plaquette deficits at each site in $s$. The full deficit is $D$ from [the action estimate](ACTION.md). For either massless vacuum density $w$, [window_average](FluxPrice.lean) gives

$$
n^4\int\mathrm{window}\,w\,dU=|s|\int D\,w\,dU .
$$

For all sufficiently large sides and $1\le\beta\le n^2$, [window_range](FluxPrice.lean) bounds $\beta\int\mathrm{window}\,w\,dU/\int w\,dU$ above and below by positive universal constants times $|s|$.

For $t>0$ let $\mathrm{rough}$ mean some oriented face based in $s$ has operator distance at least $t$ from one. On this event $t^2\le2\,\mathrm{window}$. Thus [rough_bound](FluxRough.lean) yields

$$
\frac{\int_{\mathrm{rough}}w\,dU}{\int w\,dU}
\le C\frac{|s|}{\beta t^2}.
$$

[at_period](FluxTrajectory.lean) and [cutoff](FluxVacua.lean) give zero limiting fraction when the last ratio tends to zero.

The magnetic projection weight requires a separate argument. [FluxProjection](FluxProjection.lean) translates each spectral entry, including repeated sites with different colours. Taking the minimum over the centre in [FluxSpread](FluxSpread.lean) preserves translation invariance. [window_source](FluxAverageSource.lean) gives the same site identity. The [sector floor](FluxFloor.lean) and [exponential moment](FluxMoment.lean) pay the same bound with a universal constant for the integral of the projection weight at every radius below a fixed positive one, on sufficiently fine lattices.

[Preserved windows](FluxPreserve.lean) removes the same event from this integral and the vacuum. A sufficiently small universal upper bound on $|s|/(\beta t^2)$ suffices. [Fixed windows](FluxFixed.lean) permits any positive tolerance and any finite cardinality bound depending on the period. The retained divisor is positive eventually. Existence of a lower margin and boundedness of all separated pairs are each equivalent to their retained versions. The estimates do not give the lower margin or control roughness on the entire four-dimensional volume.

## Complex separated tests

For separated complex profiles $f,g$, [variation](FluxLocalSource.lean) integrates the modulus of the marked integrand, including the gauge weight. The factor $(Za)^2$ and the divisor $Z_{\mathrm P}(0)$ are unchanged. [dominated](FluxLocalSource.lean) controls that modulus pointwise by a test-dependent constant times the nonnegative projection weight at every sufficiently small radius. Consequently [total_variation_iff](FluxAbsolute.lean) makes the eventual bound for every signed pair equivalent to the eventual bound for every such absolute integral. This uses all separated profiles to control each fixed profile.

Let $S$ be the rough event. In [left_quotient](FluxDelete.lean), $\mathrm{part}(S)$ is the complex numerator on $S$ with the original divisor, and $\mathrm{lost}$ is the fraction of the vacuum on $S$. Thus

$$
\mathrm{restrictedPair}
=\frac{\mathrm{pair}-\mathrm{part}(S)}{1-\mathrm{lost}},\qquad
|\mathrm{part}(S)|\le \mathrm{variation}(S)
\le K(f,g)\frac{|s|}{\beta t^2}.
$$

The last bound requires the separated upper test. For every sufficiently late period, suppose $t$ is eventually positive and $|s|/(\beta t^2)$ tends to zero in the cutoff. Then $\mathrm{lost}$ tends to zero as well. With the upper test, [same_limits](FluxCommon.lean) proves that for each separated pair, at every sufficiently late period, the two quotients converge to the same prescribed complex number along exactly the same cutoff sequences tending to infinity. This statement neither selects a subsequence nor assumes convergence of its numerator and denominator separately.
