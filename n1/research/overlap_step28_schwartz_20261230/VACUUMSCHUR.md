# The massless coarse marginal has the same leading Schur form

[Construction](CONSTRUCTION.md) · [Fixed-boundary correction](FLUCTUATION.md) · [Stationary Hessian](STATIONVALUE.md) · [Integrated Wilson action](INTEGRATED.md) · [Berezin disintegration](SIGNEDFIBER.md) · [Whitney energy](WHITNEY.md) · [Verification](VERIFY.md)

## What changes after integrating the fermions

Fix a positive period $N$ and an article cutoff $c$. Let $P(0)=1$
be a curve of coarse fields with $C^2$ link entries and velocities
$\sum_a A^a_e T_a$, $T_a=-i\sigma_a/2$. In `ChargeLimit.Thermal` put

$$
 M_{\beta,c}(V)=D_{\beta,c}(V)\,p(V),\qquad
 p(V)=\operatorname{Re}\bigl(\mathrm{gluinoIntegral}(
 \mathrm{opposite}\ N,V,0,0)\bigr).
$$

Here $D$ is the actual Haar integral of the Wilson density at fixed
two-link product. $M$ is `Signed.density` in the positive mass
orientation. The field-independent Berezin phase in the original
complex convention cancels between numerator and denominator in the
normalized functional. See [the finite-volume identity](SIGNEDFIBER.md).
Both factors are strictly positive along the curve near zero in one
neighborhood valid for all real $\beta$ (`Vacuum.support`).

[`Vacuum.integrated`](ChargeLimit/VacuumLimit.lean) proves

$$
 \lim_{\substack{\beta\to+\infty\\t\to0,\ t\ne0}}
 \frac{4}{\beta t^2}
 \log\frac{M_{\beta,c}(1)}{M_{\beta,c}(P(t))}
 =\frac14\sum_{a=0}^2\mathrm{Whitney.schur}(A^a).
$$

The Lean statement writes a difference of real logarithms.
`Vacuum.agree` proves the joint limit and both iterated limits.
`Vacuum.ordered` needs only a tangent at zero when the $\beta$ limit
is taken first. For **each** $\beta>0$, `Vacuum.fixed_temperature` and
[`Vacuum.exact_coefficient`](ChargeLimit/VacuumRate.lean) identify
the $t$ limit as

$$
 \mathrm{Model.coefficient}(\beta,c,P)
 - \frac{4}{\beta}\,\frac{1}{2}
   \left.\frac{d^2}{dt^2}\right|_{0}\log p(P(t)).
$$

Thus the proof keeps the quadratic response of the vacuum even on
sequences with $\beta t^2\to0$.

## Why the correction is controlled

1. [The projector](ChargeLimit/VacuumProjector.lean) is smooth to
   every finite order on the slack domain of the original convergent
   series. [The Wilson matrix](ChargeLimit/VacuumWilson.lean) is
   extended to ambient complex link entries over the reals. Composition
   with the projector and the finite polynomial Pfaffian gives
   [a local smooth extension](ChargeLimit/VacuumOverlap.lean) at the
   regular unit field. Equality with the article factor is used on
   regular SU(2) fields. No spectral differentiability is imposed on
   an arbitrary field.
2. [`Vacuum.stationary`](ChargeLimit/VacuumRotation.lean) uses the
   identity and three constant color rotations. Each gives the same
   first derivative by gauge invariance and their velocities add to
   zero. This step eliminates a possible $1/(\beta t)$ term.
3. [Local Taylor expansion](ChargeLimit/VacuumTaylor.lean) now gives a
   [finite secant limit](ChargeLimit/VacuumSecant.lean). Its product
   with $4/\beta$ vanishes on the product filter. The gauge part uses
   the independent [integrated Wilson theorem](INTEGRATED.md).

The neighborhood and estimates on the Pfaffian can depend on $N$.
There is no assertion of a uniform fermion gap, a continuum
interchange, or positivity away from the supported regular fields.
