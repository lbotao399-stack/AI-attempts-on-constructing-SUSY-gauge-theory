# Independent review of the omitted-tail Schur arithmetic

**Pass at the stated conditional scope.** Reviewer: ChatGPT, GPT-6
Astra Pro, `/root/current_margin_audit`; human operator: Li Botao.
The reviewed interval program is independently authored by `/root`.
I inspected its arithmetic and its mapping to the conditional coefficient,
then replayed it against its unchanged receipt with exit status zero.
This review adds no primary method group or physical completion credit.

| Reviewed file | SHA256 |
| --- | --- |
| `review_vacuum_schur_tail.py` | `9546c325675b3957d89896a8d3577bd2f8f045139a6ed7f912ddc26bd0fe7c85` |
| `vacuum_schur_independent_receipt.json` | `32bed51dddb00533f108a056e488d3e411d6df42ce1c203f4b947edda4e04074` |

## Exact interval directions

The logarithm routine is the positive series for
\(\log[(1+z)/(1-z)]\). Its omitted part is bounded above by
\(2z^{97}/[97(1-z^2)]\) after 48 terms. Thus both endpoints of
\(\beta_{36}/2=8\log2+4\log(3/2)\) have the stated directions.

For an omitted Bessel order \(n\), the coefficient is exactly

\[
\frac{n^2}{36^4}\sum_{k=0}^{\infty}
\frac{(\beta_{36}/2)^{n-1+2k}}{k!(n+k)!}.
\]

The exponent \(n-1\), factorial, and factor \(36^{-4}\) are correct.
The program sums \(k=0,\ldots,23\). Its first omitted term uses
\(24(n+24)\), and the ratio controlling all following terms uses
\(25(n+25)\). Every term is increasing in the positive half-coupling;
evaluating the lower sum at the lower endpoint and the geometric upper
sum at the upper endpoint is valid.

The successive positive coefficient ratio for \(n\ge230\) is at
most \((\beta_{36}/2)(n+1)/n^2<1/30\). This expression decreases
with \(n\). Consequently the uncomputed positive tail after order
235 is less than its order-235 upper bound divided by 29.
At \(-1\), the six signs for orders 230 through 235 are exactly
\(-,+,-,+,-,+\). The subsequent alternating remainder lies between
minus the order-236 coefficient and zero. Bounding that coefficient
by the order-235 upper bound divided by 30 gives the correct lower
endpoint. No complement subtraction is used to estimate either tail.

The conversion to \(k_{228}(1)^6\) reverses the positive-tail
endpoints. The conversion to \(k_{228}(-1)^6\) reverses the
alternating-tail endpoints. All bases of these sixth powers are
strictly positive under the executed inequalities.

## Overlap subtraction and the large integer powers

The overlap defect is evaluated through the exact determinant identity

\[
\begin{aligned}
&(1+36^{-96})\{k_{228}(1)^{12}+k_{228}(-1)^{12}\}
-\{k_{228}(1)^6+36^{-48}k_{228}(-1)^6\}^2\\
&\qquad=\{k_{228}(-1)^6-36^{-48}k_{228}(1)^6\}^2.
\end{aligned}
\]

The program proves the unsquared difference positive. It therefore
may square the lower and upper endpoints in order. Its lower ratio
uses the upper positive denominator, and its upper ratio uses the
lower denominator. This gives the strict defect endpoints
\(2^{-2073}\) and \(2^{-2072}\) without subtracting two intervals
near one.

There are exactly \(497662\) unmarked selected signs. The ratio of
the two finite star values is less than \(2^{-241}\), so the first
factor before exponentiation lies between \(2(1-2^{-240})\) and
\(2\). Bernoulli's inequality gives its powered bounds
\(2^{497661}\) and \(2^{497662}\).

For the second factor, its overlap defect lies in \((0,1)\), and
497662 times that defect is less than one. Bernoulli's inequality
applied to the reciprocal factor gives a lower bound equal to the
product divided by one plus that product, hence strictly greater
than half the product. The usual Bernoulli inequality gives the
strict upper bound equal to the product. Combining the already
certified \(2^{18}<497662<2^{19}\) therefore yields

\[
497661+18-2073-1=495605,\qquad
497662+19-2072=495609.
\]

Both exponents in the frozen receipt are correct. The result is a
conditional center-orbit coefficient. It is not a value of either
physical electric center, an outer continuous Haar integral, a global
certificate obstruction, or an original mass-tuning certificate.
Those exclusions agree with the receipt; no correction is required.
