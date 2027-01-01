# One-step determinant formula in the actual two-link model

[Construction](CONSTRUCTION.md) · [First correction](FLUCTUATION.md) · [Haar normalization](LOCALHAAR.md) · [Signed density](SIGNEDFIBER.md) · [Verification](VERIFY.md)

## Statement and signs

Work at fixed period. Let $A_V(x)$ be the actual Wilson action
`Force.action` at free links $G_V x$, with coarse product $V$.
$G_V$ is the rooted classical minimum. Write $Q(V)$ for the original
cutoff product there, $p(V)$ for the positive-orientation zero-mass
fermionic factor and $S(V)=4A_V(1)$. Use the [translated chart](LOCALHAAR.md)
and its $d=135N^4$ independent real axes to define

$$
 H_V=D^2(A_V\circ\Phi)(0),\qquad
 B(V)=\tfrac12\log\det H_V-\log Q(V),\qquad
 B_{\mathrm f}(V)=B(V)-\log p(V).
$$

For the actual costs $R_\beta=(4/\beta)\log(D_\beta(1)/D_\beta(V))$
and $R_\beta^{\mathrm f}$ with $D_\beta$ replaced by $D_\beta p$,
[`Fluctuation.loops`](ChargeLimit/GaussLoops.lean) proves positivity
of all three logarithm inputs on a group neighborhood of the identity
and the limits

$$
\begin{aligned}
 \frac\beta4(R_\beta(V)-S(V))&\longrightarrow B(V)-B(1),\\
 \frac\beta4(R_\beta^{\mathrm f}(V)-S(V))&\longrightarrow B_{\mathrm f}(V)-B_{\mathrm f}(1).
\end{aligned}
$$

The separate gauge theorem `gauge_loop` applies throughout the uniform
small-total domain. The common neighborhood for the signed statement
can depend on the period and cutoff. The limits fix the boundary first.
They give a finite one-step correction. No multi-step beta function,
ultraviolet uniformity or exchange of derivatives with a limit is used.

## Determinant calculation

* [`Gaussian.entries`](ChargeLimit/GaussBasis.lean) uses the axes
  $(e,i)$, a free tree link and a Pauli component. It computes actual
  Hessian entries and proves strict positivity on nonzero vectors.
  The anchored constraints remove the gauge directions before this
  determinant is taken.
* [Normalize an orthogonal basis](ChargeLimit/GaussNormalize.lean)
  for the form to get $T$ with $T^\top H_V T=I$. The
  [congruence calculation](ChargeLimit/GaussDet.lean) gives
  $\det H_V(\det T)^2=1$ and
  $|\det T|=1/\sqrt{\det H_V}$.
* [Independent Gaussian factors](ChargeLimit/GaussProduct.lean) and
  the [real change of variables](ChargeLimit/GaussTheorem.lean) give
  $\mathcal G(A_V)=(\sqrt{2\pi})^d/\sqrt{\det H_V}$.
  The real product volume here uses the stated axes.
* [`Fluctuation.explicit`](ChargeLimit/GaussWilson.lean) substitutes
  the formula into the prefactor. The common Haar density and standard
  Gaussian factor cancel between boundaries. The inverse square root
  then contributes **positive** one-half log determinant to the
  negative log cost. The multiplicative factors $Q,p$ contribute with
  **negative** signs.
