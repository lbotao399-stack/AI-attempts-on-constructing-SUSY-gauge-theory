# Exponential row tails for the inverse in the trace

[Construction](CONSTRUCTION.md) · [Trace formula](TRACEFORMULA.md) · [Green operator](GREEN.md) · [Verification](VERIFY.md)

Let $H$ be the translated free Hessian at vacuum in the actual
[Gaussian axes](ChargeLimit/GaussBasis.lean). The injection
$\iota:(e,a)\mapsto(\mathrm{slot}(e),a)$ views each such axis as
a unit vector in the full fine field. Write $G$ for the
[projected inverse](GREEN.md) of the Hessian of the real chart
action at zero, with the classical parameter set to zero.
[`FreeHessian.entries`](ChargeLimit/ShellInverse.lean) proves

$$
 (H^{-1})_{ij}=4(G\,\mathbf e_{\iota(j)})_{\iota(i)} .
$$

[`FreeHessian.decay`](ChargeLimit/ShellDecay.lean) therefore gives
constants $M,D>0$, $0<q<1$, independent of the period, with

$$
 \sum_j |(H^{-1})_{ij}|\le M,\qquad
 \sum_{\iota(j)\notin Q_n(\iota(i))}|(H^{-1})_{ij}|
 \le D q^n.
$$

Here $Q_n$ is the periodic fine-lattice cube in `Chart.Near`.
These bounds use absolute values before summation, including on
small periods where the cube may wrap.

The [extension by zero](ChargeLimit/ShellAxes.lean) on every
reserved edge takes a Gaussian basis vector to the corresponding
full unit vector. Its [action identity](ChargeLimit/ShellVacuum.lean)
is exact at arbitrary free coordinates. The chart action is four times
the Laplace action. Differentiation and polarization give the
[bilinear identity](ChargeLimit/ShellBilinear.lean). Restricting
the matrix product to the free axes uses the zero entries on the
reserved coordinates, and the two normalizations then give the
factor four above. No infinite-volume inverse is assumed.
