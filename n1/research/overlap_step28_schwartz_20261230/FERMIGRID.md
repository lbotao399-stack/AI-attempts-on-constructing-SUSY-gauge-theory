# A uniform massless free row bound at every cut

[Dispersion](DISPERSION.md) · [Trace insertions](MASSLESSTRACE.md) · [Growing periods](GROWING.md) · [Verification](VERIFY.md)

Let $D_0$ be `Paper.overlap cut (trivialField N)` and $G=D_0^{-1}$.
The [two inverse identities](ChargeLimit/FermiGreen.lean) use the
article's antiperiodic free determinant theorem. For every positive
period $N$, every choice of the four cuts, and every fixed component
$p$ (one site, spin and adjoint color), [`Propagator.row`,
`col` and `uniform`](ChargeLimit/FermiRows.lean) give

$$
  \sum_q |G_{pq}|^2=\sum_q |G_{qp}|^2
   =\frac1{N^4}\sum_k \lambda(k)^{-1}\le 576 .
$$

The result controls the Euclidean norm of each row and column by 24.
Taking the trace over all components would add the factor $12N^4$.
No uniform bound on the spectral norm of $G$ is asserted.

## Identification with the finite matrix

Write $\theta_i=\pi(2\ell_i+1)/N$ with
$\ell_i=k_i$ when $2k_i<N$ and $\ell_i=k_i-N$ otherwise,
$0\le k_i<N$. These labels give [distinct antiperiodic
phases](ChargeLimit/FermiPhase.lean) with $-\pi<\theta_i\le\pi$.
The point $\pi$ occurs once in odd periods. The translation proof
of [orthogonality](ChargeLimit/FermiPairs.lean) cancels two seam
signs in the product. The [full matrix](ChargeLimit/FermiFourier.lean)
$T$ includes the identity on spin and color and satisfies
$T^\ast T=TT^\ast=N^4 I$.

With $m=-1+\sum_i(1-\cos\theta_i)$ and
$r^2=m^2+\sum_i\sin^2\theta_i$, the [chiral identity and
Hermitian part](ChargeLimit/FermiStar.lean) imply

$$
 D_0^\ast D_0=\tfrac12(D_0+D_0^\ast),\qquad
 \lambda(k)=\tfrac12(1+m/r).
$$

The [Gram action](ChargeLimit/FermiGram.lean) is scalar on each
joint eigenspace of the hopping operators. Thus the action of
$GG^\ast$ there is $\lambda(k)^{-1}$. In [taking a diagonal
entry](ChargeLimit/FermiDiagonal.lean) exactly one spin and color
label contributes for each $k$. Normality gives the column identity.

## Size of the sum

For $d(j)=\min(j+1,N-j)$ put $b(k)=\prod_i\sqrt{d(k_i)}$.
The [principal zone estimate](ChargeLimit/FermiWeight.lean)
and the [four-variable inequality](ChargeLimit/FermiGeometric.lean)
give $9N^2\lambda(k)\ge\sum_i(2\ell_i+1)^2\ge4b(k)>0$.
Reflecting the labels and summing
$1/\sqrt{j+1}\le2(\sqrt{j+1}-\sqrt j)$ yields
[$\sum_j 1/\sqrt{d(j)}\le4\sqrt N$](ChargeLimit/FermiDepth.lean).
A [product of four sums](ChargeLimit/FermiProduct.lean) followed by
[division by the volume](ChargeLimit/FermiTrace.lean) gives
$(9/4)\,4^4=576$. The constant has not been optimized.
