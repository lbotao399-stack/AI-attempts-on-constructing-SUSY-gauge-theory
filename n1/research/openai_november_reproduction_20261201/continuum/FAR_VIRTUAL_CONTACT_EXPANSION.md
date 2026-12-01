# Controlled near-external, far-virtual contact expansion

In the native positive kinetic transfer \(X\), keep the original signed AP
normalization \(Z=\operatorname{Tr}X^N\), all exterior heat powers, and the
literal marked contacts. For a genuine single-slot mark \(A=A^\dagger\),
the off-resonant scalar transport and its symmetric marked contact give
\(
 X^{1/2}[B,A]X^{1/2}
\), with
\[
 B_{pq}=\tfrac12\coth\!\bigl(\tfrac12\log(\lambda_p/\lambda_q)\bigr)
 (H_{\rm hi})_{pq},\qquad X|p\rangle=\lambda_p|p\rangle .
\]
Only this joined scalar term is treated here: the explicit \(L_A\), other
grouped marks, intermediate virtual shell, and true partition derivative
remain precisely as in the original trace. \(H\) below is the original
hermitian centered scalar and \(H_{\rm hi}\) equals \(H\) on matrix blocks
where its smooth high cutoff equals one.

Fix an external energy window of width \(w\) in \(-\log X\), with spectral
projection \(P\) and transfer interval \([\lambda_* e^{-w},\lambda_*]\),
and choose internal projectors \(Q_+\), \(Q_-\) at energy at least \(d\)
above the upper edge and at least \(d\) below the lower edge, respectively.
Take \(d\) at or beyond the high-cutoff plateau. Use only the desired
physical compressions in \(P\); this does not impose a global absolute
energy assumption on the physical thermal sums, as explained below.

## Exact finite-rank expansion at each block

For \(Q_+\), put \(z=X_{Q_+}/\lambda_*\), \(u=1-X_P/\lambda_*\);
\(0\le z\le e^{-(w+d)}\) and \(0\le u\le 1-e^{-w}\).
The kernel multiplying \(PHQ_+\) in \(PBQ_+\) is exactly
\[
 c(u,z)=\frac12+\frac{z}{1-z-u}
       =\frac12+\sum_{j=0}^\infty
          u^j\frac{z}{(1-z)^{j+1}} .
\]
Here \(u\) acts on the left and \(z\) on the right. Write
\(f_0(z)=\frac12+z/(1-z)\) and
\(f_j(z)=z/(1-z)^{j+1}\) for \(j\ge1\). The part of
\(P[B,A]P\) with this internal projector is therefore, exactly,
\[
 \sum_{j=0}^{\infty}
 \Big(u^j P H Q_+ f_j(z) Q_+ A P+\text{adjoint}\Big).
 \tag{1}
\]
For \(Q_-\), replace the two variables by
\(z=(\lambda_*e^{-w})X_{Q_-}^{-1}\),
\(u=1-(\lambda_*e^{-w})X_P^{-1}\),
which obey the same bounds, and reverse the overall sign in (1).
Only bounded spectral functions on the indicated projectors enter.
Indeed \(\frac12\coth(\frac12\log(\lambda_p/\lambda_q))
=\frac12+\lambda_q/(\lambda_p-\lambda_q)\) for the upper-energy
internal band, and exchanging the signs of the log energies gives
its negative for the other band. The low external block is not a
rotation commutator of two compressed marks: the adjoint in (1)
adds rather than subtracts.

The expansion is convergent in operator norm for the scalar block
\(PBQ_\pm\) since the sum of the products of the left and right
multiplier norms is finite. This uses separated spectral blocks,
not a global norm bound for the odd coth multiplier.

## Error measured at the original AP pairing

Let \(X_P\) carry the two original exterior heat powers \(a,b\ge 0\),
\(a+b=N\), after splitting the heated marked slots. For a bounded
reader \(J\) use \(\mathcal B(D,J)=
 Z^{-1}\operatorname{Tr}(X_P^a D X_P^b PJP)\).
The block may also pair rectangular sub-compressions, by inserting
the specified commuting spectral subprojections on the reader's
sides. Let \(\omega(T)=\operatorname{Tr}(X^N T)/Z\), and use the
actual quadratic budgets
\[
 h_Q=\omega(P H Q H P),\qquad
 a_Q=\omega(P A Q A P).
\]
The latter is read as the operator form
\( (Q A P)^\dagger Q A P\), e.g. when the corresponding original
electric marked moment is finite. For a non-selfadjoint \(A\)
the two adjoint sandwiches must instead retain the appropriate
separate budgets for \(A\) and \(A^\dagger\).
Move \(X_P^{N/2}\) to either side of \(D\); the conjugated reader has
norm at most \(e^{Nw/2}\|PJP\|\) because
\(|a-N/2|\le N/2\) and the energy width is \(w\).
The remaining two factors
\(Z^{-1/2}X_P^{N/2}P H Q\) and
\(Z^{-1/2}Q A P X_P^{N/2}\) have Hilbert-Schmidt norms
\(\sqrt{h_Q},\sqrt{a_Q}\). Cauchy–Schwarz keeps the actual \(Z\) exactly.
After retaining \(j=0,\ldots,k\), the absolute AP error for either band
with its adjoint is bounded by
\[
 2e^{Nw/2}\|PJP\|\,\sqrt{h_Q a_Q}\;
 \frac{z_0}{1-z_0}\frac{\rho^{k+1}}{1-\rho},\qquad
 z_0=e^{-(w+d)},\quad
 \rho=\frac{1-e^{-w}}{1-z_0}<1 .
 \tag{2}
\]
If only the \(PHQ_\pm\) term is compressed to a rectangle the same
estimate applies termwise by taking the appropriate side projections
in its budgets. Spectral compression proves the identities first
and passage for these averaged traces follows from the two finite
weighted Hilbert-Schmidt budgets; no bare inverse heat factor on
the \(Q\) space is needed.

For \(w=O(1/N)\), \(d=\log^{-r}N\), fixed \(r>0\), (2) is bounded
by \(C d^{-1}(Cw/d)^{k+1}\|PJP\|\sqrt{h_Q a_Q}\).
Thus any inverse polynomial accuracy is possible for **this**
replacement if the indicated true normalized budgets and the reader
are at most polynomial. The \(j=0\) leading mark is the
energy-frozen contact \(PHQ f_0(z)QAP+\mathrm{h.c.}\), with sign
as in (1); its retained signed pairing need not be small.

There is no need to postulate that the physical thermal measure
lives in a single absolute low-energy band. For relative external
gaps \(\le R/N\) with \(R\) fixed, tile the spectrum with windows of
width \(1/N\), keep all window pairs with index difference bounded
by \(\lceil R\rceil+1\), and use a joint external interval of
width at most \((\lceil R\rceil+2)/N\) for each pair. One may use
the blockwise mask (include the whole chosen rectangles) rather
than assert a uniform multiplier norm for a sharp diagonal cutoff.
The true quadratic budgets for a rectangle use its actual left
and right spectral projections; each window appears boundedly
many times. For example, summing \(h_{Q,i}=\omega(P_i H Q H P_i)\)
over window pairs is bounded by that multiplicity times
\(\omega(H^2)\), since \(Q\le1\); the \(A\) budgets obey the analogous
bound. The product sum is then controlled by Cauchy–Schwarz.
A smoother relative mask can instead be included if its Fourier
\(L^1\) modular norm is bounded. This construction isolates far
virtual terms in every selected near-external block with no
global truncation of the thermal history.

The residual work is now a signed true-current comparison of the
retained effective contacts (and the untouched shell and literal
Ward terms), not the truncation in (2). The bounded reader and moment
hypotheses must be checked for any proposed physical use; no
estimate for an unbounded reader, physical current denominator,
mass bracket, or score follows solely from this expansion.

## First squared-moment variant for an unbounded original reader

The native centered scalar is bounded at finite spatial volume (its
one-slice hole operator has size \(O(N^3)\)). One may use this operator
bound instead of its true quadratic budget in (2), in exchange for
allowing an unbounded \(J\) with the genuine quadratic budget
\(j_P=\omega(PJ^\dagger P J P)\).
For one term of (1) write exterior heat powers as
\(\lambda_*^a(X_P/\lambda_*)^a\) and
\(\lambda_*^b(X_P/\lambda_*)^b\), so the remaining powers have norm at
most one. Apply the ordinary Schatten \(\infty,2,2\) trace bound to
the bounded first factor \(P H Q\) (including its left multipliers
and \(f_j(z)\)) and to the two factors \(Q A P\), \(P J P\). The scalar
\(\lambda_*^N/Z\) in front of their product of unweighted squared
norms costs at most \(e^{Nw}\) when comparing both positive quadratic
traces with \(X_P^N/Z\). In detail, each squared norm is at most the
corresponding true weighted squared norm multiplied by
\(Ze^{Nw}/\lambda_*^N\); the square roots recover precisely one copy
of that factor. The resulting error is
\[
 2e^{Nw}\|H\|\sqrt{a_Q j_P}\,
 \frac{z_0}{1-z_0}\frac{\rho^{k+1}}{1-\rho}.
 \tag{3}
\]
For the adjoint term one can retain separate reader moments of the
opposite real/complex orientation if the marks are not self-adjoint.
On rectangles use the actual column-side trace for each of the
two quadratic forms; the exterior heat exponents are unchanged.

Thus the tiling argument extends to polynomial physical squared
moments of an unbounded original reader, without assuming any
uniform operator norm for its low-energy blocks. Weighted
\(\omega(A^\dagger A),\omega(J^\dagger J)\) (and unlike-adjoint
moments when needed) suffice whenever finite by the native
Casimir/first-generator estimates. This is a bound on the
replacement error using those existing moments, not a corresponding
bound on the sign or size of an individual retained effective mark.
