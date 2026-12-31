# Operators obtained before continuous rotations

[Guide](README.md) · [Joint Ward and spectrum proof](GAPS.md) · [The common domain](SMOOTH.md) · [Heat flow](FLOW.md) · [Later physical charges](PROOF.md)

## Results

On the Hilbert completion of the positive-side words,
[`Calculus.maximal`](ChargeLimit/OperatorBound.lean) proves that the
closure of each chiral action is the **maximal adjoint** of the
paired action. The result extends to every
[finite noncommutative polynomial](ChargeLimit/OperatorPolynomial.lean)
in the four actions. In particular, every formally symmetric such
polynomial on the word classes is essentially self-adjoint.

The [four lower translations](ChargeLimit/OperatorTranslation.lean)
belong to this polynomial algebra. For every realization of the
word heat flow, [`Evolution.generator`](ChargeLimit/OperatorGenerator.lean)
identifies their entire closed graphs. For $U$ the strong real
translation group reconstructed from that flow,
\[
  (u,v)\in\operatorname{graph}(\overline{P_\mu})
  \quad\Longleftrightarrow\quad
  \left.\frac{d}{dr} U(r e_\mu)u \right|_{r=0}= i v
\]
in Hilbert norm. The domain and value statements use precisely the
lower-index convention of `Paper.QuantumTheory.momentum`.

Take as inputs [`Gaps.Calculus`](ChargeLimit/GapAction.lean) and
the positive-time pairing on all words. The latter is the
`reflected` conclusion of [`Gaps.Data.laws`](ChargeLimit/GapMeasured.lean).
The same conclusion supplies `EuclideanWords` and hence an
[`Evolution`](ChargeLimit/WordEvolution.lean). There is no input of
a Wightman theory, a physical charge, a self-adjoint generator,
invariance under real translations of the initial domain, or
uniqueness of the vacuum.

## From paired entries to closed graphs

Let $j$ send words to their Hilbert classes. Write $K_t$ for positive
heat, so $K_t jx=j S(t,0)x$. A pair $A,B$ satisfies
\[
  \langle jx,K_t jAy\rangle=\langle jBx,K_t jy\rangle,\qquad t>0.
\]
By strong recovery of heat at zero this also holds with $K_t=1$.
Thus each operator [preserves the radical](ChargeLimit/OperatorPairing.lean)
and descends to $jD$. The two identities and density give
$jA S(t,0)x=K_t jAx$ and the corresponding formula for $B$.
The [chosen section](ChargeLimit/OperatorDomain.lean) in the
definition of the operator has no effect on the word classes.

Suppose $K_t A$ is bounded on $jD$ at each fixed $t>0$. By density
and [extension](ChargeLimit/OperatorHeat.lean), every $K_t u$ lies
in the domain of $\overline A$. For $u\in\operatorname{dom}(B^*)$
write $v=B^*u$. Testing the regularized graph against $jD$ gives
$\overline A K_t u=K_t v$. Taking $t$ to zero proves
$B^*\subseteq\overline A$. The reverse inclusion is formal
adjointness and closedness.
[`Paired.maximal`](ChargeLimit/OperatorMaximal.lean) needs the
boundedness estimate only on the $A$ side.

## Why the bounds hold

The [trace of the mixed relation](ChargeLimit/OperatorEnergy.lean)
gives exactly
\[
 \sum_{i=0,1}(\|K_t jQ_i x\|^2+\|K_t jQ_i^\sharp x\|^2)
  =4\operatorname{Re}\langle jx,K_{2t}jH x\rangle.
\]
The [heat secant estimate](ChargeLimit/WordEnergy.lean) bounds this
by $2(\|jx\|^2-\|K_t jx\|^2)/t$. Thus each action has bound
$\sqrt{2/t}$ after heat. Split time [at each product](ChargeLimit/OperatorProducts.lean),
using $K_t AB=(K_{t/2} A)(K_{t/2} B)$ on the word domain. A finite
polynomial has a bound for every $t>0$. Its partner conjugates the
coefficients, exchanges paired actions and reverses products.
The polynomial is evaluated on the common domain **before**
closure. There is no claim that multiplying separately closed
operators gives the closure of their product.

## Identifying the translations

Pauli trace orthogonality inverts the mixed relation with coefficients
$\sigma^\mu_{ji}/4$. The resulting polynomials are formally symmetric.
At each $t>0$, differentiate the complex translation
[along a line](ChargeLimit/OperatorDirection.lean) through $it e_4$.
The derivative $L_{t,\mu}$ is a bounded operator. The imaginary
direction for time and real directions for space, paired against the
dense word classes, [give](ChargeLimit/OperatorRate.lean)
$L_{t,\mu} jx=i K_t jP_\mu x$. Thus $L_{t,\mu} u=i K_t v$ on the
closed graph.

Use the [group property](ChargeLimit/OperatorInterior.lean) to move
this derivative along the damped real orbit. Integrate from $0$ to
$r$ and pull the bounded operator $K_t$ outside the integral.
Now let $t$ decrease to zero to [obtain](ChargeLimit/OperatorBoundary.lean)
\[
 U(r e_\mu)u-u=\int_0^r i U(s e_\mu)v\,ds .
\]
This proves the strong derivative. Conversely, differentiating the
invariant inner product with a translated word gives the weak
adjoint test. Maximality proves the reverse implication.

The actions here start from Euclidean word identities. Identifying
a physical charge with the limit of the actual smeared supercurrent
requires the additional tests of [the physical construction](PROOF.md).
