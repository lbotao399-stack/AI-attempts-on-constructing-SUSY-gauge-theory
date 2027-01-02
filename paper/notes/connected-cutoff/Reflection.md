# The paired evolution and the two reflection planes

## Positive evolution

[GramEvolution](GramEvolution.lean) works on finite complex matrices.
For arbitrary drift $A$ and finitely many channels $D_i$, set

$$
\mathcal L(M)=AM+MA^\dagger+\sum_iD_iMD_i^\dagger .
$$

Nonnegative time is included by replacing $A,D_i$ with $uA,\sqrt{u}D_i$.
For $t>0$ the following identity holds in the original operator order.

$$
 t^{-1}M+\mathcal L(M)+tAMA^\dagger
 =t^{-1}(I+tA)M(I+tA)^\dagger+\sum_iD_iMD_i^\dagger.
$$

The right side preserves the positive cone. Every power of this map
does too. Its exponential is the norm limit of positive sums, and
the cone is closed. The term $t^{-1}\mathrm{Id}$ in the generator
multiplies the exponential by the positive scalar $e^{1/t}$.
Remove it at each fixed $t$ and use continuity at $t=0$. This proves
$\exp(\mathcal L)(M)\ge0$ for $M\ge0$ without a bound uniform in the
diverging shift. The intermediate generator includes a correction,
which is absent from the limiting evolution.

## Mixed blocks and integration

Take any finite sample of half configurations $x$. Apply the preceding
theorem to block-diagonal matrices with blocks $A_x,D_i(x)$. Extraction
of the $xy$ block intertwines this generator with

$$
\mathcal L_{xy}(M)=A_xM+MA_y^\dagger+\sum_i D_i(x) M D_i(y)^\dagger.
$$

[Block extraction](GramEvolution.lean) proves the intertwining of the two
exponentials using the convergent power series. Individual mixed
blocks need not be positive.

Let $T_{xy}=\exp(\mathcal L_{xy})$, let $B_x,F_x$ be arbitrary matrices
and $v_x$ arbitrary complex vectors. The kernel for a whole insertion is

$$
f(x,y)=\operatorname{Re} v_x^\dagger T_{xy}\left(
 F_x\,T_{xy}(B_x B_y^\dagger)\,F_y^\dagger\right)v_y.
$$

The initial block matrix is the product of a stacked column of $B_x$
with its adjoint. Evolution, conjugation by the block diagonal of $F_x$,
and a second evolution preserve its positivity. Contracting against
the stacked $v_x$ gives a nonnegative sample sum, including repeats.
Half weights and linear combinations of tests can enter the endcaps.

[GramIntegral](GramIntegral.lean) only requires integrability of the
diagonal and of the kernel on two independent samples. For a probability
law $\mu$, let $D=\int f(x,x)\,d\mu(x)$ and $I=\iint f(x,y)\,d\mu(x)d\mu(y)$.
The expected sum over $n$ independent samples is nonnegative, hence
$nD+n(n-1)I\ge0$. If $I<0$, any integer $n>1+D/(-I)$ contradicts
this inequality. [The paired integral theorem](GramEvolution.lean) combines the results.
The proof uses no joint choice of eigenvectors or measurable square roots.

## Support of the retained trace

[TraceStrip](TraceStrip.lean) uses the actual two-link Wilson kernel and
the local log weight $L_k$ of [LocalTrace](LocalTrace.lean).
Assign to each site the real trace of its twelve diagonal entries times
$u/4$, subtracting $6\log 2$. Set $r=2+2k$.
Shrink the two coordinate intervals $[0,\lfloor N/2\rfloor)$ and
$[\lfloor N/2\rfloor,N)$ by $r$ at each end. Denote the interior sums
by $L_+,L_-$ and the sum on their complement by $S$. Then

$$
L_k=L_++L_-+S,\qquad
e^S e^{L-L_k}=e^{-L_+}e^{-L_-}e^L .
$$

For even $N$ the cuts are the two reflection planes. Each interior
sum uses only fine links starting strictly inside its half, including
the second link of each coarse transport. The strip has at most
$4rN^3$ sites and reads coarse links with both ends in the enlarged
strip of radius $2r$. The explicit bound is

$$
|S|\le4rN^3\left(3|u|(16+8192(511/512)^k)+6\log 2\right).
$$

## Physical identifications still needed

To use the paired kernel, derive its mixed channels and endcaps with
the physical seam, spin frame and ordered reflection on the doubled
lattice. Identify the two interior factors under that reflection.
With those identifications, taking the common gauge measure to be
$e^S W_\beta dU$ in the heat comparison would leave the two interior
factors in the endcaps. The [vacuum estimate](MassBounds.md) must
then hold for this precise law. The physical law uses $W_\beta dU$.
A further estimate of the effect of the strip on normalized marked
observables is essential. Its shrinking fraction of the volume leaves
an extensive bound in the three tangential directions. No implication
from locality alone is used.
