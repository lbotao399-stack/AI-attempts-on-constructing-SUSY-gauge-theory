# An exponential obstruction to the pure Wilson comparison

[Guide](README.md) · [Positive mass](MASS.md) · [Opposite-pair lower bound](NEUTRAL.md) · [Absolute estimates](MINORS.md) · [Proof audit](VERIFY.md)

The partition ratio in the elementary absolute estimate is inevitably
large. For **every** positive integer period $N\ge3$, **every** real
bare coupling and **every** admissible cutoff the following hold.

\[
 0< Z_{\rm vac}\le e^{-3N^4/98} Z_{\rm Wilson},\qquad
 R=\frac{Z_{\rm Wilson}}{Z_{\rm vac}}\ge e^{3N^4/98}.
\]

The masses $Z$ use the same Wilson weight with the same cutoff.
$Z_{\rm vac}$ includes the massless Pfaffian divided by its reference
orientation. The estimate is
[`Pressure.fermionic_gap` and `loss_lower`](ChargeLimit/PressurePartition.lean).
Along any scaling trajectory in the target, for all integers $p,q\ge0$,

\[
 \frac{a^{-p}(Na)^q}{R}\longrightarrow0
\]

by [`Pressure.superpolynomial`](ChargeLimit/PressureGrowth.lean).
Consequently a proof replacing the entire fermion numerator by a
volume-independent constant and integrating against just the Wilson
weight incurs a superpolynomial loss. This is an obstruction to that
estimate. The conclusion gives no lower bound on a non-vacuum
correlation, whose numerator can decay with the vacuum.

## The fixed-field calculation

Let $d=12N^4$ and $F(A)=\mathrm{tr}(A^\dagger A)$. Fix any regular
coarse gauge field and any of the seam choices. Write $K$ for the
Wilson operator with mass $-1$, $H=\gamma_5 K$,
$V=\gamma_5\,\mathrm{sign}(H)$ and $D=(1+V)/2$.
The spectral calculation uses the article's `Paper.Step02` and the
pinned Wilson-frame library from the [donor project](VERIFY.md).
No mod-four index restriction is needed.

1. **Norm of $K$.** The directional increments $L_i$ of the Wilson
   frame satisfy $L_i^\dagger L_i=L_i^\dagger+L_i$. Hence $1-L_i$
   is unitary. The identity $K=3-\sum_{i=1}^4(1-L_i)$ gives
   [`norm_seven`](ChargeLimit/PressureWilson.lean).
2. **The exact anti-Hermitian part.** Let $T_i$ be the covariant
   translation with its antiperiodic sign. The eight terms in
   $K-K^\dagger=\sum_i(\gamma_i T_i-\gamma_i T_i^\dagger)$ are
   unitary up to sign. Their matrix entries have disjoint supports
   because the [eight neighbors](ChargeLimit/PressureSteps.lean) are
   distinct. This is where periods one and two are excluded. Thus
   [`wilson_exact`](ChargeLimit/PressureGap.lean) gives
   $F(K-K^\dagger)=8d$.
3. **Transfer to $D$.** The sign commutes with $H$, so $V$ is unitary
   and $V^\dagger K=K^\dagger V$. In particular
   \[
    K-K^\dagger=(1-V^\dagger)K+K^\dagger(V-1).
   \]
   By [the Frobenius estimates](ChargeLimit/PressureMetric.lean),
   $8d\le4\|K\|^2 F(1-V)\le196 F(1-V)$.
   The parallelogram identity gives
   $F(D)=d-F(1-V)/4\le(97/98)d$.
4. **Determinant.** For arbitrary square $A$ multiply
   $x\le\exp(x-1)$ over the eigenvalues of $A^\dagger A$.
   This gives [`det_exp`](ChargeLimit/PressureDet.lean),
   $|\det A|\le\exp((F(A)-d)/2)$. In particular
   \[
     \left|\frac{\operatorname{Pf}(CD)}{\operatorname{Pf}C}\right|
     =|\det D|^{1/2}\le e^{-d/392}=e^{-3N^4/98}.
   \]
   The [fixed-field theorem](ChargeLimit/PressureGap.lean) allows
   a vanishing determinant. Integration uses the support and
   nonnegativity proved in Step 3 of the article.

[A matching bound in volume order](BULK.md) gives $R\le e^{KV}\beta^6$
for $V=N^4$ and all sufficiently large $\beta$, with one constant
per cutoff. The [exponential moment](ACTION.md) controls the loss
on the high-action tail.

The numerical rate is an explicit rigorous bound. Optimality of this
constant and the existence of a thermodynamic pressure limit are
separate questions.
