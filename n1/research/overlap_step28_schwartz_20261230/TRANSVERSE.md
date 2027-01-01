# Two symmetric, transverse one-step corrections

[Construction](CONSTRUCTION.md) · [Trace evaluation](TRACEFORMULA.md) · [Six limits](EXCHANGE.md) · [Verification](VERIFY.md)

In the full real coarse chart let $B_c$ denote the gauge loop potential
and $B_{{\rm f},c}$ its signed massless counterpart. Their
[Fréchet Hessians](ChargeLimit/ResponseForms.lean) at zero are
`gaugeForm` and `signedForm`. For either Hessian $D$, the first
correction to the corresponding Schur coefficient, scaled by
$\beta/4$, is $D(A,A)/2$. This follows from
[`diagonal`](ChargeLimit/ResponseForms.lean) and the
[identified limits](TRACEFORMULA.md). Both Hessians are symmetric
continuous bilinear maps. No polarization assumption is needed.

The following is a finite lattice gauge Ward identity. With the
usual forward difference $(\nabla w)_i(x)=w(x+e_i)-w(x)$,
[`gradients`](ChargeLimit/ResponseWard.lean) proves
$D(A,\nabla w)=D(\nabla w,A)=0$ for every real three-colour site
function $w$ and every coarse field $A$. For the unit pulse
$E^a_{x,i}$, [`transverse`](ChargeLimit/ResponseWard.lean) gives
the pointwise version

$$
 \sum_{i=0}^3
 \left[D(A,E^a_{x-e_i,i})-D(A,E^a_{x,i})\right]=0.
$$

## Proof route

1. [Smoothness](ChargeLimit/ResponseSmooth.lean) in the complete
   finite-dimensional chart follows from the smooth rooted minimizing
   field, the partial Hessian calculation and the regular overlap
   determinant at the vacuum. All first derivatives vanish by the
   existence of the quadratic ray limits in every direction.
2. [`tangent_secants`](ChargeLimit/ResponseTangent.lean) proves the
   **loop potential** limits on *any* path with `Tree.Tangent P A`.
   Only the velocity at zero is required here. The inverse chart
   [recovers that velocity](ChargeLimit/ResponseVelocity.lean).
   The local Lipschitz bound on the gradient controls the error from
   changing the path by $o(t)$. The stronger hypotheses of
   [`formula`](ChargeLimit/TraceFormula.lean) continue to apply to
   the differentiated finite-temperature integral.
3. [`minimum_gauge`](ChargeLimit/ResponseGauge.lean) lifts a coarse
   transformation to the fine lattice and uses both directions of
   the global minimum inequality. Exact invariance of the conditional
   density gives invariance of the gauge loop via its fixed-boundary
   limit. [`signed_invariance`](ChargeLimit/ResponseIdentity.lean)
   uses the gauge identity of the actual gluino integral on the
   regular support, with zero source.
4. A site transformation by inverse ordered exponentials
   [adds the forward gradient](ChargeLimit/ResponseGrad.lean) to
   the tangent. Identifying diagonal limits and using symmetry gives
   the two bilinear identities. [The point-source stencil](ChargeLimit/ResponseDivergence.lean)
   includes coincident periodic sites without a minimum-period exception.

This checks gauge transversality. Conservation of the continuum
supersymmetry current requires separate Ward and limit estimates.
