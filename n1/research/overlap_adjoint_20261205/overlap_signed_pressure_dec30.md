# The two logarithms of the occupied transfer

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16–C17, Xu U03–U04.
Li Botao, operator. OpenAI Codex GPT-6 /root, 30 December 2026 UTC.
[Input 42a81928e](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42a81928e1875a6eeb373e76d745aff12588e321).
[Lean verification](SignedPressure/README.md).

Use [November Lemma 119.2, (119.17)–(119.21)](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=968)
and the paired orientation of [Rectangular (3)–(4)](overlap_occupied_determinant_dec24.md).
Keep the native smooth row and matching odd widths $M,LM$ of
[Free angle](overlap_free_angle_dec30.md), with odd block side $L$
and positive coarse period $m$. Use the endpoint norm $\|\cdot\|_a$
of [Signed cell §1](overlap_signed_cell_dec30.md) at $a=b/L^3$.
There exist $b,\varepsilon>0$ independent of $m,M,L$ for which the
following holds. Take the fine and coarse adjoint plaquette defects,
the adjoint coarse to straight segment differences, the modulus of the
wave multiplier minus one and $\|C_{\rm gr}\|_a$ for the incoming
graph all at most $\delta$, with $\delta L^{56}\le\varepsilon$.

## 1. Real interpolation

Write $W=R\mathcal P$ for the padded transfer, $\mathcal P$ for the
input projection, $U$ for the target chiral mask and $Q$ for the
inverse on the two ranges. By the [frame theorem](FreeAngle/FreeAngleFrame.lean),
$$
 WQ=U,\qquad QW=\mathcal P,\qquad
 Z=WW^\dagger+1-U,\qquad Z'=W^\dagger W+1-\mathcal P
$$
with both completed Grams positive definite. For $X=Z,Z'$ and $0\le t\le1$,
$$
 X_t=1+t(X-1),\qquad
 \log X=\int_0^1(X-1)X_t^{-1}\,dt .
 \tag{1}
$$
On eigenvalue $x>0$ the primitive is $\log(1+t(x-1))$.
The integrand is continuous up to both endpoints. Diagonalization
gives (1), self-adjointness and $\operatorname{Tr}\log X=\log\det X$.
See [Segment](SignedPressure/SignedPressureSegment.lean) and
[Kernel](SignedPressure/SignedPressureKernel.lean).

Write $B$ for the free inverse constant in [Signed cell (7)](overlap_signed_cell_dec30.md).
Every real eigenvalue $x$ of the corresponding free Gram is at least
$((B^2+1)L^2)^{-1}$. Thus
$$
 1-t+tx\ge\min(1,x)\ge((B^2+1)L^2)^{-1}.
$$
The free symbol $F$ is replaced by $1+t(F-1)$.
Its strip bound is preserved since the bound is at least one.
The lift preserves the identity. Hence
$$
 X_t-\mathcal V(1+t(F-1))=t(X-\mathcal V(F)).
$$
Use $C L^{12}$ for the direct lift estimate, $C'\! L^{14}$ for
the inverse lift estimate with free inverse coefficient $2(B^2+1)$,
and $A\delta L^{42}$ for the Gram error of Signed cell §5.
The [interpolation estimate](SignedPressure/SignedPressureLift.lean)
uses the same constants for every $t$ and gives
$$
 \|X_t^{-1}\|_a\le 2 C' L^{14},\qquad
 \|X-1\|_a\le C L^{12}+A\delta L^{42}+1 .
$$
For any weighted row or column sum $r$ of $(X-1)X_t^{-1}$,
write $D=2C' L^{14}$ and $E=C L^{12}+A\delta L^{42}+1$.
Submultiplicativity and $t(X-1)X_t^{-1}=1-X_t^{-1}$ give
$$
 r\le ED,\qquad tr\le1+D,\qquad
 (1+tE)r\le E(1+2D).
$$
Integrating, including $t=0$, gives for both Grams
$$
 \|\log X\|_a
 \le(1+4 C' L^{14})\log(2+C L^{12}+A\delta L^{42}).
 \tag{2}
$$
The constants with all slot factors are in
[the two comparisons and their logarithms](SignedPressure/SignedPressurePair.lean).

## 2. The scalar

The two complements enter the subtraction in different orders,
$$
 Z-1=W(W^\dagger-Q),\qquad Z'-1=(W^\dagger-Q)W .
$$
Consequently $Z_t^{-1}W=W(Z'_t)^{-1}$. Cyclicity gives
$$
 \operatorname{Tr}((Z-1)Z_t^{-1})
 =\operatorname{Tr}((W^\dagger-Q)W(Z'_t)^{-1}).
$$
Integrating (1) proves
$$
 0<\sqrt{\det Z}=\sqrt{\det Z'},\qquad
 \log\sqrt{\det Z}=\tfrac12\operatorname{Tr}\log Z
                 =\tfrac12\operatorname{Tr}\log Z'.
 \tag{3}
$$
This is the modulus of the rectangular determinant. For quaternionic
data the paired orientation in Rectangular (4) identifies the positive
root with the occupied coefficient itself. The Gram calculation alone
does not fix a complex phase.

## 3. Retained entries

Let $S$ include the wave factor. From [Signed cell (5)](overlap_signed_cell_dec30.md)
at zero rate, the opposite row and column estimates and
$L^2|w|=1/\sqrt L$ give $\|S\|_{\rm op}\le 2\,\mathrm{endCost}$
with $\mathrm{endCost}=12\exp(12\,\mathrm{nativeRate})$.
The projections have norm at most one and $\|1+C_{\rm gr}\|_{\rm op}\le2$.
The four transfer blocks therefore give
$$
 \|W\|_{\rm op}\le2+\|S\|_{\rm op}+2\|S\|_{\rm op}+1 .
$$
The exclusion estimate for $Z$ and $\|1-U\|_{\rm op}\le1$ imply
$$
 \|\log Z\|_{\rm op}\le
 \log\max\{(3+6\,\mathrm{endCost})^2+1,\ 2(B^2+1)L^2\}.
$$
Since $UW=W$, every discarded row of $Z-1$ vanishes, hence so does
that row in (1). At each of $m^4$ coarse sites, $U$ retains two
spins and three colors on each of $L^4$ fine slots and one coarse
slot. The [retained trace and final bound](SignedPressure/SignedPressureAmount.lean)
are therefore
$$
 \operatorname{Tr}U=6(L^4+1)m^4,\qquad
 \left|\log\sqrt{\det Z}\right|\le
 3(L^4+1)m^4\log\max\{(3+6\,\mathrm{endCost})^2+1,\ 2(B^2+1)L^2\}.
 \tag{4}
$$
This is a one-step bound before integrating over fields.
Equation (2) controls the two endpoints. Neither (2) nor (4) bounds
the sum over all connected sets of links read by a diagonal term.
A cutoff-independent ratio for the marked and empty histories and
the physical spectral gap require additional estimates.
