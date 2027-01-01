# Quantitative Schur expansion of the nonlinear stationary branch

[Construction](CONSTRUCTION.md) · [Varying period](JOINT.md) · [Stationarity](STATIONARY.md) · [Linear response](GREEN.md) · [Reduced action](STATIONVALUE.md) · [Global extrema](GLOBALGAP.md) · [Verification](VERIFY.md)

## A volume-independent estimate in a supremum ball

Use ordered link coordinates, and write $\|A\|_\infty$ for the largest
absolute color component of a coarse tensor. Write $\|A\|_2^2$ for the
**sum** of squares with no volume factor. Denote the fine stationary
section by $X_s(A)$ and the linear tree minimizer by $R A$.
Set $q(A)=\mathrm{Tree.effective}(A)$, the three-color Whitney
Schur form, and let

$$
 F_s(A)=\mathrm{action}(c,s,X_s(A))-\mathrm{action}(c,s,0),
 \qquad h=|s|+\|A\|_\infty .
$$

For every `Bounds` witness for the cutoff,
[`Chart.Bounds.cubic`](ChargeLimit/CubicTheorem.lean) gives
$\varepsilon,C,D>0$ such that, for **all** periods, $h<\varepsilon$
implies

$$
\begin{aligned}
 |F_s(A)-q(A)/4| &\le C h\,\|A\|_2^2,\\
 \|X_s(A)-R A\|_2^2 &\le (Dh)^2\,\|R A\|_2^2,\\
 \|D X_s(A) B-R B\|_2^2 &\le (Dh)^2\,\|R B\|_2^2,\\
 |D^2 F_s(A)[B,B]-q(B)/2| &\le C h\,\|B\|_2^2 .
\end{aligned}
$$

The last two lines hold for every direction $B$, with no smallness
condition on $B$. The derivatives are with respect to $A$. Subtraction
of the constant in $F_s$ is immaterial for the Hessian, and the Lean
statement uses `L.reduced s` there. At $s=0$ the first error is cubic
in the field. The parameter $s=4/\beta$ incorporates the actual smooth
cutoff on the chart.

This result requires small **individual components**. In particular,
$\|A\|_2^2$ may grow with volume. The [separate identification with the
global extremum](GLOBALGAP.md) requires small total squared chord.
The estimates here are for the stationary branch. Differentiating a
conditional partition function requires further arguments.

## Proof map

1. The [one-square Hessian](ChargeLimit/CubicAtom.lean) is locally
   Lipschitz in its 12 real link coordinates and $s$. Six-square
   incidence gives the [diagonal](ChargeLimit/CubicDrift.lean)
   and [mixed](ChargeLimit/CubicMixed.lean) estimates. No factor
   counting all plaquettes enters the constants.
2. Apply the scalar mean value theorem to the action with its quadratic
   term subtracted. A second mean value identity keeps an intermediate
   Hessian in the same smaller ball.
   [`Modulus.expand`](ChargeLimit/CubicExpansion.lean) bounds the error
   at any fine input by $6K r\,\|X\|_2^2$ when both $\|X\|_\infty$
   and $|s|$ are at most $r$.
3. The [linear optimizer](ChargeLimit/CubicSize.lean),
   [stationary point](ChargeLimit/CubicMass.lean) and
   [linearized response](ChargeLimit/CubicLinear.lean) have uniform
   total mass bounds in terms of the corresponding coarse mass.
   Strong convexity against the zero-filled seed supplies the missing
   free coordinates. A small negative term is absorbed on the smaller
   ball. This works even for negative $s$.
4. For the [value](ChargeLimit/CubicPinch.lean), test the nonlinear
   minimum at the linear optimizer and the quadratic minimum at the
   nonlinear section. For the [Hessian](ChargeLimit/CubicHessian.lean),
   repeat the comparison at the linearized background using the exact
   response formula.
5. To recover the sharper **distance** bound, let $Z$ be the difference
   of the two optimizers and $Y$ the flat optimizer. The flat form
   pairs $Y$ and $Z$ to zero. For the background form $H$,
   $H(Y,Z)+H(Z,Z)=0$. For the section this uses an intermediate point
   that can depend on the direction. The
   [rescaled test](ChargeLimit/CubicStability.lean) puts $768KrY$
   in the mixed estimate, uses $H(Z,Z)\ge\|Z\|_2^2/128$, and absorbs
   half the result. [Both applications](ChargeLimit/CubicOptimizer.lean)
   retain the square of $r$ in the squared distance.
