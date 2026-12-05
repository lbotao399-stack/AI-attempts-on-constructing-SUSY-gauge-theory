# Complete gauge-word contraction has bounded kinetic insertion energy

5 December 2026. Human operator: Li Botao. Author: OpenAI ChatGPT,
GPT-6 Astra Pro, `/root/overlap_audit`. Existing Issue150, task
`cliff40-16`, PR292. Scientific input
`d43738025b4c6b7a4e8691e8e89e557bfacc2a07`; instruction main
`e845c9e2142ea5f679c229685ccc703efa0a819e`.

The result is an exact operator bound for the original full Wilson
kinetic convolution and **all** fundamental matrix-entry channels.
It is uniform over the entire representation spectrum. It is not yet
an energy estimate for the traceless four-leaf magnetic source or for
the logarithm of the interacting transfer.

The root requested a local gauge-word energy mechanism following the
actual thermal magnetic contact lower bound. The author supplied the
complete-contraction cancellation and Bessel estimates below.
`/root/source_integrability` supplied the exact full-channel
counterexample in Section4; that section is a coauthored contribution.
The distinct final review is separate.

## 1. Exact full one-link contraction

Keep the original normalization `T_k=-i sigma_k/2` and the complete
one-link Wilson convolution `K_e`. Its eigenvalue on spin `j` is

\[
\lambda_j=\frac{2e^{-\beta}}\beta I_{2j+1}(\beta),
\qquad \beta>0,
\]

as derived in [the full Haar theorem][haar], equation(1). The positive
modified Bessel function is denoted there by `I_n`. Multiplication by
the original fundamental matrix `U_e` acts on a full auxiliary
two-component index. The following half trace contracts **both** of
its input and output indices:

\[
\frac12\operatorname{tr}_{\mathbf2}
 \left[U_e^\dagger
  \left(-\log(K_e/\lambda_0)\otimes I_2\right)U_e\right].
                                                               \tag{1}
\]

This is equivalently one half the sum of the four multiplication-entry
quadratic forms. Their squared multipliers sum to `2I`, so the map is
unital. Every remaining gauge link and every original Fock coordinate
is tensored with the identity. The auxiliary contraction is an exact
operator calculation, not a replacement of the physical magnetic source.

The full tensor product of spin `j` with spin `1/2` contains spins
`j+1/2` and, for `j>0`, `j-1/2`. Its exact complete weights in(1) are

\[
\frac{j+1}{2j+1},\qquad\frac{j}{2j+1}.                  \tag{2}
\]

To verify the normalization, use the full normalized matrix elements
of spin `j`. For either tensor-product summand, the sum over the two
fundamental indices on each side of the matrix element gives the
dimension ratio `(2j'+1)/(2j+1)`. Normalization of that full output
matrix element contributes the inverse ratio once. The prefactor
one half in(1) leaves `(2j'+1)/(2(2j+1))`, which is(2).
This calculation includes every left and right magnetic member.
Full left and right equivariance cancels all off-diagonal representation
terms. At `j=0` the second weight is exactly zero because that
tensor-product summand does not exist.

Writing the existing Bessel order as `n=2j+1`, subtraction of the
original logarithmic kinetic operator gives the exact scalar eigenvalue

\[
\frac{(n+1)\log(I_n/I_{n+1})
       -(n-1)\log(I_{n-1}/I_n)}{2n},\qquad n\ge1.        \tag{3}
\]

Every Bessel function in this note has the same argument `beta`.
The lower term in(3) is zero at `n=1`; no negative-spin channel is
inserted or discarded.

## 2. Uniform estimate at every Bessel order

The positive Neumann formula in [the full Haar theorem][haar],
equation(2), gives
`I_n^2>I_(n-1)I_(n+1)` for every positive integer `n`.
Combine it with the exact recurrence
`I_(n-1)-I_(n+1)=2n I_n/beta`. This yields

\[
\boxed{\operatorname{arsinh}(n/\beta)
 <\log\frac{I_n}{I_{n+1}}
 <\operatorname{arsinh}((n+1)/\beta).}                  \tag{4}
\]

For the first inequality, Turan gives
`I_(n-1)/I_n<I_n/I_(n+1)`; subtract `I_(n+1)/I_n` and
use the recurrence. For the second inequality, Turan at `n+1`
gives `I_(n+2)/I_(n+1)<I_(n+1)/I_n`. The recurrence at
`n+1` then gives

\[
\frac{I_n}{I_{n+1}}-\frac{I_{n+1}}{I_n}
<\frac{2(n+1)}\beta.
\]

Both directions follow by the strict monotonicity of `2 sinh`.
In particular(4) holds at `n=1` and every `beta>0`.

The logarithms `log(I_n/I_(n+1))` are positive and strictly increase
with `n`, again by Turan. Formula(3) is therefore positive. For its
upper bound, apply the upper estimate in(4) to its positive term
and the lower estimate at order `n-1` to its negative term. At
`n=1` that negative coefficient is zero. The result is bounded by

\[
\begin{aligned}
&\frac{(n+1)\operatorname{arsinh}((n+1)/\beta)
 -(n-1)\operatorname{arsinh}((n-1)/\beta)}{2n}\\
&\quad\le\frac1{2n}\int_{n-1}^{n+1}\frac{2x}{\beta}\,dx
 =\frac2\beta,                                         \tag{5}
\end{aligned}
\]

because the derivative of `x arsinh(x/beta)` is
`arsinh(x/beta)+x/sqrt(beta^2+x^2)<=2x/beta` for every `x>=0`.

Consequently the entire one-link operator satisfies

\[
\boxed{\begin{aligned}
0\le{}&\frac12\operatorname{tr}_{\mathbf2}
 \left[U_e^\dagger
  \left(-\log(K_e/\lambda_0)\otimes I_2\right)U_e\right]
       +\log(K_e/\lambda_0)\\
\le{}&\frac2\beta I.
\end{aligned}}                                                     \tag{6}
\]

The difference initially acts on complete finite linear combinations
of Peter--Weyl matrix elements. Formula(3) and the uniform bound(5)
give its unique bounded extension. Each multiplication entry also
preserves the logarithmic quadratic-form domain: its four complete
positive forms in(1) sum to the original form plus a bounded form.
Thus(6) is meaningful on the original full domain, without a
representation cutoff. The same bound holds for the inverse link.

Individual upward energy differences are not uniformly bounded:
(4) implies `log(I_n/I_(n+1))>log(2n/beta)`. The finite quantity in(6)
comes from the exact complete-channel cancellation in(3).

## 3. An actual full plaquette word

For a spatial plaquette on the original lattice, its four links are
distinct. Keep its original matrix word with both inverse links.
The full logarithmic kinetic operator is the sum over all original
links, with normalization `lambda_0^(3N^3)`.

For the contribution of a link absent from the plaquette, multiplication
commutes with that link's operator and its contracted defect is zero.
For a link present in the word, all other link multipliers commute
with its logarithmic kinetic operator. Their matrix products cancel
by unitarity and by the complete two-component trace; no commutation
of two fundamental matrices is needed. The remaining contraction is
exactly the one-link expression(6), with its correct orientation.
Summing the four unchanged link contributions gives

\[
\boxed{\begin{aligned}
0\le{}&\frac12\operatorname{tr}_{\mathbf2}
 \left[U_p^\dagger
  \left(-\log(K/\lambda_0^{3N^3})\otimes I_2\right)U_p\right]
       +\log(K/\lambda_0^{3N^3})\\
\le{}&\frac8\beta I.
\end{aligned}}                                                     \tag{7}
\]

All links outside the word, the full Fock identity and all gauge
representations remain in(7). A simple word with any fixed number of
distinct links has the corresponding bound `2/beta` per link; words
with repeated links require their full product calculation and are
not included in this statement.

## 4. Exact obstruction to the generic logarithmic congruence step

The actual potential transfer has the full noncommuting factorization
`T=(sqrt(v)L)^dagger K(sqrt(v)L)`. All fundamental multiplication
entries commute pointwise with `sqrt(v)L`, so their complete contraction
does commute with this congruence when applied to `K` itself.
It does not commute with taking the operator logarithm.

Operator Jensen for the convex function `-log` gives the lower bound
on the contracted logarithm by the logarithm of the contracted
operator. It does not give the required upper bound on the
logarithmic defect. In fact the generic implication using only that
upper bound and the exact multiplication-congruence property is false.

Here is `/root/source_integrability`'s exact counterexample. It is a
two-coordinate algebra fixture, tensored with the complete Fock identity;
it is not a replacement of the original Haar measure. Take

\[
K=\begin{pmatrix}13&6\\6&4\end{pmatrix},\qquad
A=\operatorname{diag}(1/\sqrt{13},1/2),
\]

and two full SU(2) coordinate values

\[
U(1)=\frac1{\sqrt2}\begin{pmatrix}1&1\\-1&1\end{pmatrix},
\qquad
U(2)=U(1)\operatorname{diag}(e^{i\pi/3},e^{-i\pi/3}).
\]

Denote their complete half-trace contraction as in(1) by `Phi` in
this paragraph. All four multiplication entries are nonzero and all
are retained. The contraction fixes diagonal matrix entries and
multiplies off-diagonal entries by `1/2`. It is unital, trace preserving
and not idempotent. Every diagonal multiplier, including `A`, has
the exact property `Phi(A^dagger K A)=A^dagger Phi(K)A`.

The characteristic identity `K^2-17K+16I=0` gives eigenvalues
`16,1` and `log K=(K-I)log16/15`. Consequently

\[
\begin{aligned}
\lambda_{\max}[\operatorname{Phi}(-\log K)+\log K]
 &=\frac15\log16<\frac14\log10,\\
AKA&=\begin{pmatrix}1&3/\sqrt{13}\\3/\sqrt{13}&1\end{pmatrix},\\
\lambda_{\max}[\operatorname{Phi}(-\log(AKA))+\log(AKA)]
 &=\frac14\log\frac{\sqrt{13}+3}{\sqrt{13}-3}
 >\frac14\log10.                                      \tag{8}
\end{aligned}
\]

The first strict comparison is exactly `2^16<10^5`. The second is
`(sqrt(13)+3)/(sqrt(13)-3)=(11+3sqrt(13))/2>10`, since `13>9`.
The full orthogonal diagonalization of `AKA` has eigenvalues
`1+3/sqrt(13)` and `1-3/sqrt(13)`. Scaling `K` by `1/16`
leaves both logarithmic defects unchanged because the contraction
is unital. Thus normalization of the kinetic top eigenvalue cannot
repair the false implication.

This counterexample refutes the generic transformer argument using
the upper bound alone. Its finite-dimensional defect has eigenvalues
of both signs. It does not disprove a different theorem that also
uses the nonnegative defect and the original full Haar structure in(6).
No such stronger interacting-transfer theorem is proved here.

## 5. Physical source and acceptance scope

Likewise(7) retains every fundamental matrix-entry channel of one
whole unitary plaquette. The physical magnetic source is the traceless
four-leaf clover contracted with the full Majorana spinor. Its scalar
channel subtraction and cross-leaf interference are absent from(7).
They must be computed before a bound on that physical source can be
inferred. The actual thermal contact lower bound supplies a positive
contact size; it does not resolve either of these logarithmic energy
requirements.

The adjacent exact verifier evaluates the full Clebsch maps, including
all left and right magnetic members, both tensor-product outputs and
all four multiplication channels. It checks the exact weights and
off-diagonal cancellations and the four-link matrix-word cancellation
with noncommuting SU(2) matrices. It also checks all four nonzero
channels, both exact spectra, the congruence identity and the strict
integer comparisons in(8). The full-order proof is(4)--(6), not a finite
spectral test. No Ward sign, original gate or score claim is made.

[haar]: bounded_haar_translation.md
