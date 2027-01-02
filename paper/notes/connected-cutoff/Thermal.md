# The finite-time matrix element in the orientation of Paper

The calculation uses $J=C\gamma_5$, $Q=(1+\gamma_5)/2$, and the actual
Hermitian adjoint Wilson kernel $H$ with the chosen cuts. Write
$A=e^{uH/2}$, $P=(1+\tanh(uH/2))/2$. The reference bra fills $Q$.
The ket is obtained by applying the exterior power $\Gamma(A)$ to
the pair wave with skew matrix $J$.

## The boundary equation

[The finite-time CAR proof](ThermalGaussian.lean) requires no
idempotence for $P$. The transported pair wave has skew matrix
$AJA^T$. For the boundary operator of [Boundary](Boundary.lean)
the annihilation term has creator coefficient

$$
(AJA^T)^T J (1-P)v = A^2(1-P)v = Pv.
$$

It cancels the creator term, including its sign. Here $J^T=-J$,
$J^TJ=1$, $AJ=JA^T$. For $x=u\lambda/2$ on each eigenvalue,

$$
2\cosh x\,(1-P_\lambda)=e^{-x},\qquad
2\cosh x\,P_\lambda=e^x.
$$

Thus $A^2(1-P)=P$ at every real $u$. Applying the CAR recurrence with
the original ordered word gives the Gaussian with kernel

$$
J(P-(1-Q))=C\,\frac{1+\gamma_5\tanh(uH/2)}{2}.
$$

The calculation is linear in the entire Grassmann insertion. It does
not factor the reading into single-letter expectations.

## The scalar and its sign

Let $s$ be the matrix element of $\Gamma(A)$ between two copies of
the pair wave. Take the empty reference projection and the identity
insertion in the same recurrence. The vacuum coefficient is one, so
the oriented Berezin integrals satisfy

$$
s\,\mathrm{Ber}\big(e^{\lambda^T J(P-1)\lambda/2}\big)
=\mathrm{Ber}\big(e^{-\lambda^T J\lambda/2}\big).
$$

Taking squared norms and cancelling the determinant of $-J$ gives
$|s|^2 |\det(1-P)|=1$. [The spectral calculation](ThermalSpectrum.lean)
takes the product of the first scalar identity above. The trace of
$H$ vanishes direction by direction. Each Wilson summand commutes
with the gamma matrix in its direction. Conjugation by that matrix
reverses the grading and preserves the trace. This argument also
covers a one-site period. Consequently

$$
|\det(1-P)|\,2^{12N^4}
\exp\left(\operatorname{Tr}\log\cosh(uH/2)\right)=1.
$$

Since $A=(e^{uH/4})^\dagger e^{uH/4}$, the scalar is a squared norm.
This determines the phase without moving through gauge-field space.
In the normalization of [TraceLaw](TraceLaw.lean),

$$
s=2^{6N^4}\exp\left(\tfrac12\operatorname{Tr}\log\cosh(uH/2)\right).
$$

[The physical reading](ThermalReading.lean) therefore equals this
scalar times the heat Berezin integral divided by the original
nonzero mass integral. At no stage is the massless overlap inverted.

## The vacuum of the propagated wave

Positivity of $s$ alone does not imply positivity against the reference
bra. For that matrix element compress $A^2$ with $Q$ and set
$B=(QA^2Q)^{1/2}$. The projection and $A$ intertwine with $J$ under
transpose. The same holds for $B$ by polynomial interpolation on the
finite spectrum. The pair forms seen by the bra satisfy

$$
Q A J A^T Q^T=Q A^2 Q J=B J B^T.
$$

The occupied line is fixed by $\Gamma(Q)$. Since $BQ=QB$,
$\Gamma(B)$ commutes with the projection onto that line. Thus the
vacuum reading is

$$
\langle\mathrm{filled}(Q,J),\Gamma(A)\,\mathrm{pairWave}(J)\rangle
=\left\|\Gamma(B^{1/2})\,\mathrm{filled}(Q,J)\right\|^2.
$$

If the right side vanished, $\Gamma(QA^2Q)$ would kill the filled
state. Its quadratic form on this state equals the squared norm after
applying $\Gamma(A)$. The matrix exponential $A$ is invertible and
the reference state has norm one. This proves strict positivity at
every finite time, including configurations with massless zero modes.

## The two measures

For the doubled Wilson law $d\mu=W_\beta dU$, the ratio of the original
oriented readings is exactly the expectation in Paper.Target. Define
$R$ and the local interior factor $h$ as in [Reflection](Reflection.md).
For the time and degree in [TraceLaw](TraceLaw.lean), write $S$ for
the omitted trace strip. With $M_u(O)$ the Fock matrix element above,

$$
\int h(U)h(RU) M_u(O)\,d\mu
=2^{6N^4}\,\mathrm{heatMoment}_{e^S\mu}(O).
$$

The vacuum denominator is strictly positive and the scalar cancels
for the normalized reading. This equality is exact for arbitrary
ordered insertions. The discrepancy between normalized expectations
under $e^S\mu$ and $\mu$ remains to be bounded. The realization of
the reflected field products by the half-space operators and the
comparison of the two laws are separate from the finite-time
calibration.
