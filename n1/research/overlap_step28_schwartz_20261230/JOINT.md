# Schur expansion of the actual gauge integral in varying volumes

[Construction](CONSTRUCTION.md) · [Stationary expansion](CUBIC.md) · [Thermal error](COLD.md) · [Fixed-period result](INTEGRATED.md) · [Verification](VERIFY.md)

Write $V(A)$ for the ordered three-axis lift of the real color tensor
$A$, $m=45N^4$, $q(A)=\mathrm{Tree.effective}(A)$ and
$R_\beta(V)=4(\log D_\beta(1)-\log D_\beta(V))/\beta$ for the
integrated gauge cost. Use unnormalized sums of squares and the
maximum absolute coordinate for the supremum norm.

[`Gibbs.schur_estimate`](ChargeLimit/JointEstimate.lean) chooses
$\delta,C,K>0$ and a lower threshold on $\beta$ before the period or
the data are chosen. If $\|A\|_2^2<\delta$ then $D_\beta(V(A))>0$ and

$$
 \left|R_\beta(V(A))-\frac14 q(A)\right|
 \le K\frac m\beta+C\|A\|_\infty\|A\|_2^2 .
$$

The two errors come from different estimates. The first uses the
conditional Haar integral and uniform comparison to the global
classical minimum. The second uses the classical stationary branch.
[`total_small`](ChargeLimit/JointParam.lean) transfers the actual
chord condition and verifies exact readback in one neighborhood.
No estimate on a logarithm of an integral is deduced by interchanging
optimization and integration.

## Two filter consequences

* [`relative`](ChargeLimit/JointRelative.lean) allows an arbitrary
  sequence or net with $\beta\to\infty$, $0<\|A\|_2^2<\delta$ eventually,
  $\|A\|_\infty\to0$ and $m/(\beta\|A\|_2^2)\to0$. The error divided
  by $\|A\|_2^2$ tends to zero. The total mass may have a nonzero limit.
* [`varying`](ChargeLimit/JointVariation.lean) allows any changing
  period $N_i$ and tensors $A_i$ of eventually bounded total squared
  norm. If $\beta_i\to\infty$, $t_i\to0$, $t_i\ne0$ eventually and
  $45N_i^4/(\beta_i t_i^2)\to0$, then

$$
 \frac{R_{\beta_i}(V(t_i A_i))}{t_i^2}-\frac14 q(A_i)
 \longrightarrow 0.
$$

The velocities need no common identification across volumes. The
quadratic form itself can change with $i$. This statement uses an
explicit relation between scales. The [fixed-period proof](INTEGRATED.md)
allows arbitrary joint approach and more general smooth curves.
The varying-period statements concern the conditional Wilson factor.
The corresponding [massless fermionic comparison](VACUUMSCHUR.md)
has been established at fixed period.
