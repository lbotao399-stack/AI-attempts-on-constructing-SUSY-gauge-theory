# Local Euclidean fluxes give the forward spectrum

[Guide](README.md) · [Four derivatives](TANGENT.md) ·
[Vacuum selection](SELECTION.md) · [Scalar word data](GRAM.md) · [Physical Ward tests](WARD.md)

This part concerns the order of operations in
[Step 19(b)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e34fd4259/paper/main.tex#L282-L285).
It precedes any proof of continuous rotation invariance. Work throughout on
the finite sums with positive Gram form $G$ and the reflected shift laws.
Write $B_t(x,y)=G(x,S(t,0)y)$. This is sesquilinear even for nonlinear
representatives and $B_t(x,x)=G(S(t/2,0)x,S(t/2,0)x)$ for $t>0$.

## Paired limits

At a fixed $t>0$ and finite sum $x$, take the four [derivative
readings](TANGENT.md) $p_\mu$. In the target convention set
\[
 M_{ij}(p)=2\sum_\mu \sigma^\mu_{ij}\eta_{\mu\mu}p_\mu .
\]
At a surface indexed by $n$, let $a_i,b_j$ denote the two local variations
of $x$ and $d_{ij},f_{ij}$ the readings of the two nested orders. Each is
a word sum. [`Flux.Reading`](ChargeLimit/FluxReading.lean) requires
\[
 \begin{aligned}
 B_t(x,d_{ij})-B_t(b_i,b_j)&\to0,\\
 B_t(x,f_{ij})-B_t(a_j,a_i)&\to0,\\
 B_t(x,d_{ij})+B_t(x,f_{ij})&\to c M_{ij}(p),\quad c>0 .
 \end{aligned}
\]
The two limits with value zero move the outer action across reflection.
The normalization $c$ must be common to the four entries at this inspection.
There is no convergence assumption on the varying vectors. In particular
the nested readings can be defined by concentric surfaces at each finite
stage. No products of weak limits enter the argument.

For a spinor $u$, the [contraction](ChargeLimit/FluxMatrix.lean) of the two
Gram entries is
\[
 B_t\Big(\sum_i u_i b_i,\sum_j u_j b_j\Big)
 + B_t\Big(\sum_i\bar u_i a_i,\sum_j\bar u_j a_j\Big) \ge 0 .
\]
The transposition of $i,j$ in the second term is essential. Passing to
the limit, the real part is exactly $2c$ times the Pauli form, with the
[physical translation coefficient](ChargeLimit/Momentum.lean) of the article.
[`Flux.Test.words`](ChargeLimit/FluxReading.lean) gives the Euclidean norm
criterion, hence the full [tube action](STEPS.md).

## A single-insertion implementation

There is a second, algebraic sufficient input. Choose finite-word
variations $Q_i,\bar Q_j$ and lower translation insertions $T_\mu$ on
representatives. They may be chosen separately at each inspection.
With $\delta_Q(A,s)=QA-sAQ$ the
[single-insertion identity](ChargeLimit/FluxAction.lean) is
\[
 \delta_{Q_i}(\delta_{\bar Q_j}(A,s),-s)
 +\delta_{\bar Q_j}(\delta_{Q_i}(A,s),-s)
 =2\sum_\mu \sigma^\mu_{ij}[T_\mu,A],\qquad s^2=1.
\]
Use insertions with this identity on empty words killed by the variations
and the translations. Allow arbitrary sums and scalar multiples.
`Action.Built.close` proves the full anticommutator on every resulting
word. Indeed the displayed left side is the ordinary commutator with
$Q_i\bar Q_j+\bar Q_j Q_i$, so the difference between this operator
and the proposed translation commutes with each insertion.

[`Flux.Patches`](ChargeLimit/FluxGeneration.lean) asks for this generation,
$B_t(v,Q_i w)=B_t(\bar Q_i v,w)$ and the coordinate derivatives with
$z_\mu=B_t(x,T_\mu x)$. The time derivative of $F_x$ is $-z_3$ and
the spatial derivatives are $i z_k$. [Reflection](ChargeLimit/FluxCoordinates.lean)
forces $z_\mu$ to be real. Raising with $\eta$ gives exactly the $p$
above. [`Action.exact_reading`](ChargeLimit/FluxTransfer.lean) now gives
the three limits with constant readings and $c=1$.

## Scope of transfer

[`Generation.flux` and `Generation.patches`](ChargeLimit/FluxGeneration.lean)
only require the corresponding inspections on a lower family whose Gram
classes generate the full completion and whose shifts agree modulo null
vectors. The lower shift laws follow automatically. Even the four-derivative
test is equivalent on the two families.

These results do not establish the local shell identities, the vacuum
flux estimate or generation by any particular collection of fields.
A flat configuration by itself is insufficient for the argument. The
comparisons concern all finite sums in a generating family, including
the translated sums used in the proof of the spatial bound. The later
[Ward tests](WARD.md) still have their own hypotheses for obtaining
the actual supersymmetry operators in each sector.
