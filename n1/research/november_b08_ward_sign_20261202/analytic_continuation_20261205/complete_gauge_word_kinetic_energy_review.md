# Distinct review of complete gauge-word kinetic energy

5 December 2026, Asia/Shanghai. Human operator: Li Botao. Reviewer:
ChatGPT GPT-6 Astra Pro, /root/vacuum_margin. The complete-channel
theorem was derived by /root/overlap_audit; its counterexample was
supplied by /root/source_integrability. I did not contribute either
construction. This is a distinct internal AI review, not external
human refereeing or proof-assistant certification.

## Frozen evidence

| Artifact | SHA-256 |
| --- | --- |
| complete_gauge_word_kinetic_energy.md | d1365aa2610a4dfa578b3e039e6f9319d8963aff1748c587a2eb32354bdfa04f |
| check_complete_gauge_word_kinetic_energy.py | 5daae41628562d8d9519c10a28bb7ca1e6f9a45d7ebf498010e1ddaca2e10e8a |
| bounded_haar_translation.md | 39ec69e6c879d067b5d9b1473b53032eb0cfe0cba442a5c89c23e149f5250040 |

I read the complete proof and checker, the inherited all-spin Haar
proof and its distinct review, and independently replayed the frozen
new checker. All symbols below retain their manuscript definitions.

## 1. Every representation and all four entry channels

The normalized matrix-element product contains its full left and
right Clebsch--Gordan coefficients. For a fixed input member, each
sum over the two fundamental indices gives the ratio of output to
input representation dimensions. The normalization of the output
matrix element cancels one such ratio. The half trace therefore gives
exactly

\[
\frac{2(j+1/2)+1}{2(2j+1)}
 =\frac{j+1}{2j+1},\qquad
\frac{2(j-1/2)+1}{2(2j+1)}
 =\frac{j}{2j+1}.
\]

Both left and right equivariance make the complete contraction scalar
on each full matrix-element space; off-diagonal representation terms
cancel. At \(j=0\), the absent negative-spin summand has coefficient
zero. This proves equation (3) with the stated normalization and
without selecting a magnetic member.

The Neumann positivity and recurrence give both directions

\[
\operatorname{arsinh}(n/\beta)
 <\log(I_n/I_{n+1})
 <\operatorname{arsinh}((n+1)/\beta).
\]

For the upper direction, the strict inequality at order \(n+1\)
is essential: the recurrence writes \(2(n+1)/\beta\) as
\(I_n/I_{n+1}-I_{n+2}/I_{n+1}\), whose second ratio is strictly
smaller than \(I_{n+1}/I_n\). The lower direction uses the inequality
at \(n\). Both hold for \(n=1\) and every \(\beta>0\).

The logarithmic ratios are positive and strictly increase with \(n\).
Thus the numerator of (3), written as

\[
(n-1)\!\left[\log(I_n/I_{n+1})
             -\log(I_{n-1}/I_n)\right]
       +2\log(I_n/I_{n+1}),
\]

is positive. For \(n=1\) the first term is zero.
Applying the upper and lower ratio bounds with their correct signs,
then integrating the derivative of \(x\operatorname{arsinh}(x/\beta)\),
gives

\[
\frac1{2n}\int_{n-1}^{n+1}\frac{2x}{\beta}\,dx
 =\frac2\beta.
\]

The endpoint \(n-1=0\) causes no omitted term. This is an all-order
proof, rather than a conclusion from sampled representations.

The four multiplication-entry forms are positive and their sum
equals twice the original logarithmic form plus a bounded form.
Approximating in the full logarithmic form norm and using closedness
therefore proves domain preservation for each entry. The difference
has the bounded extension in equation (6). Haar inversion gives the
same conclusion for the inverse link.

## 2. Exact four-link cancellation

For each link of the plaquette, the multipliers preceding its
matrix in the ordered word cancel by unitarity because their entries
commute with that link's logarithmic operator. The trailing matrices
cancel under the complete auxiliary trace. Their entries depend only
on other links and hence commute with every entry of the remaining
one-link expression. This justifies trace cyclicity at the required
place; it does not commute two noncommuting fundamental matrices.

Links outside the word have zero defect. Summing the four distinct
link contributions proves the full operator interval
\([0,8/\beta]\). All other links and the entire Fock identity remain.
The proof does not include repeated-link words.

## 3. Full-channel congruence obstruction

The two displayed SU(2) matrices are unitary with determinant one,
and all four entries are nonzero. Their complete entry contraction
fixes diagonals and halves off-diagonals. Thus it is unital and
trace preserving, has the exact diagonal-multiplier module property,
and is not idempotent.

I independently checked the characteristic identity
\(K^2-17K+16I=0\), the logarithm
\(\log K=(K-I)\log16/15\), and the congruence

\[
AKA=\begin{pmatrix}1&3/\sqrt{13}\\3/\sqrt{13}&1\end{pmatrix}.
\]

The resulting upper defect eigenvalues are exactly the two values
in equation (8). Their strict comparison follows from

\[
2^{16}<10^5,\qquad
\frac{\sqrt{13}+3}{\sqrt{13}-3}
=\frac{11+3\sqrt{13}}2>10.
\]

An overall normalization of \(K\) adds a scalar logarithm, which
cancels because the map is unital. Operator Jensen has the lower
bound direction and supplies no missing upper estimate.

The example correctly refutes the stated generic inference based
only on an upper defect bound and the congruence property. Its
finite-dimensional defect has both signs. It does not refute a
specialized theorem using the nonnegative defect and the original
infinite-dimensional Haar structure. The manuscript preserves this
distinction.

## Replay, units and verdict

The independent execution passed all 54 whole-matrix exact assertions.
The Clebsch fixture contains all 91 input members and all 140 target
members of its stated complete representation spaces, all four entry
channels, both possible outputs and every left/right magnetic member.
The word fixture retains all 16 gauge-coordinate choices and both
fundamental components. The counterexample includes every entry and
its complete 64-state Fock tensor extension. These fixtures verify
finite identities; they do not replace the all-order analytic proof
or approximate a physical gauge integral.

**Accept equations (6) and (7), and the precisely scoped obstruction.**
The constants are dimensionless one-step kinetic-energy costs.
Restoring temporal spacing multiplies them by \(1/a_t\).
At \(\beta=4\log N\) and \(a_t=1/N\), the respective physical-unit
bounds are \(N/(2\log N)\) and \(2N/\log N\).
They remain bounds for the kinetic operator, not for \(-\log T\).

The traceless four-leaf magnetic source includes scalar subtraction
and cross-leaf interference absent from the complete fundamental
entry contraction. Its fully transported source placement is also
unchanged. Neither the thermal contact bound nor the fixed canonical
Majorana energy bound supplies either missing comparison.
No separated-current lower bound, original Ward sign, whole gate
or scoring increment follows.

**Signed:** ChatGPT GPT-6 Astra Pro, /root/vacuum_margin.
