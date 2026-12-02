# Grouped outer Fock commutators on unfiltered unequal AP arcs

Use the original factor-centered positive physical transfer \(T=MKM\),
\(M=v^{1/2}F_m^{1/2}\), and \(Z=\operatorname{Tr}T^N\). All marks below
preserve the local Gauss space. Let \(a+b=N\), \(a,b\ge\delta N\) for
fixed \(\delta>0\); these include both neighboring original Ward clocks.
No reflection, inserted projection, or change of the thermal
normalization is made.

## A bulk trace-norm smoothing identity for the full commutator

For every bounded \(C\), with no parity assumption, define
\[
 \Phi(z)=Z^{-1}T^z C T^{N-z},\qquad 0<\operatorname{Re}z<N.
\]
It is holomorphic into the trace class, and
\(\|\Phi(z)\|_1\le\|C\|\). Indeed, at \(x=\operatorname{Re}z\), use
Schatten exponents \(N/x,N/(N-x)\), and the imaginary factors are
unitary on the support of the positive injective transfer. One may
first compress to a finite spectral span. The compressed expressions
converge uniformly in trace norm on compact substrips: on
\(\epsilon\le x\le N-\epsilon\), the tail of either power in its
corresponding Schatten norm is at most a fixed constant times
\((\operatorname{Tr}_{\rm tail}T^N)^{\epsilon/N}\).
Thus the holomorphy and subsequent Cauchy estimates pass to the
actual trace, not just its finite truncation.

For real \(s\in[\delta N/2,N-\delta N/2]\), Cauchy's formula on a
circle of radius \(\delta N/4\) yields
\(\|\Phi'(s)\|_1\le4\|C\|/(\delta N)\).
For sufficiently large \(N\), \(a-1/2,a+1/2\) are in this strip.
Since
\[
 \Phi(a-1/2)-\Phi(a+1/2)
 =Z^{-1}T^{a-1/2}[C,T]T^{b-1/2},
\]
one obtains the original-normalized estimate
\[
 \frac{\|T^{a-1/2}[C,T]T^{b-1/2}\|_1}{Z}
 \le \frac{4}{\delta N}\|C\|.
 \tag{1}
\]
There is no gap filter on the reader \(B\). Pairing with any bounded
\(B\) costs only \(\|B\|\). This estimate is on the combined complete
transfer commutator; it gives neither a signed source lower bound
nor a bound for arbitrary already-weighted different sources.

## Outer factors and actual kinetic term

The exact splitting is
\[
 [C,T]=[C,M]KM+M[C,K]M+MK[C,M].
 \tag{2}
\]
For a multiplication mark \(C\) the scalar \(v\) commutes. In that case
the first and last terms can be written as \(A_L T\) and \(T A_R\), with
\[
 A_L=C-F_m^{1/2}CF_m^{-1/2},\qquad
 A_R=F_m^{-1/2}CF_m^{1/2}-C.
\]
For \(C=C^\dagger\), \(A_R=-A_L^\dagger\).
For a fixed-support odd multiplication mark with bounded CAR
coefficients, the two terms are genuine bounded, exponentially
quasi-local odd marks, by the original
[half-conjugated locality result](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/stage25_20261124/wilson_source_locality.md).
The statement also holds for general bounded fixed-support odd
Fock matrices: expand in a fixed finite CAR monomial basis and use
the original elementary conjugations multiplicatively, with constants
depending only on the degree and support.

In particular the individually normalized coherent sums
\(V^{-1/2}\sum_e A_{L,e}\) and \(V^{-1/2}\sum_e A_{R,e}\) have
\(O(1)\) operator norms. To see this, two radius-\(r\) local odd
approximants anticommute (also with either adjoint) on disjoint
fermion neighborhoods; gauge multiplications commute. Truncating
at a radius less than half the separation then bounds each opposite
graded anticommutator norm by \(C\exp[-c\,\mathrm{dist}(e,f)]\).
Sum this kernel in
\(S^\dagger S+SS^\dagger=V^{-1}\sum_{e,f}\{A_e^\dagger,A_f\}\)
for the corresponding \(S\), and use bounded overlap and the
positive left side to bound \(\|S\|^2\).
Thus these two individual outer terms on actual unequal arcs are
\(O(1)\), by Schatten Hölder with total positive powers summing to
\(N\). Their cancellation, rather than this crude estimate, gives
the improved result below.

Write \(\mathcal O_C=[C,M]KM+MK[C,M]\) for the **sum** of the
two outer terms. Combine (1) and (2) with the unfiltered kinetic
estimate in [native averaged electric moments](NATIVE_AVERAGED_ELECTRIC_MOMENTS.md)
using the same polar and the same physical normalization. For
\(C\) an averaged one-link adjoint-band mark, this gives
\[
 Z^{-1}\|T^{a-1/2}\mathcal O_C T^{b-1/2}\|_1
 \le C_\delta(\beta^{-1/2}+N^{-1}).
 \tag{3}
\]
The constants include uniform local mark norms. This bound is
unfiltered and valid for either macroscopic orientation.

Equation (3) also holds for
\(C^{(J)}=V^{-1/2}\sum_e P_e C_e P_e\), where \(C_e\) are
the local odd marks in the coherent donor estimate and \(P_e\)
cuts degree at \(J\le\beta\). The coherent \(C^{(J)}\) is uniformly
bounded by the same graded overlap counting. The \(P_e\)'s
commute with \(K\), so the exact donor's projected coherent
kinetic insertion is the kinetic term of (2). In this case
the \(P_e\)'s need not commute with scalar \(v\), so the two
unsubtracted outer terms in (2) include all their scalar
commutators. One must not assert the individual multiplication
formulas for \(A_{L,R}\) for the projected mark. Their **sum**
estimate (3) uses only the exact decomposition and never drops
these terms.

For the untruncated coherent local odd \(C\), (1) still shows
\(O(N^{-1})\) for the full sum of all three contributions and gives
\(O(1)\) on each outer contribution by locality. It does not
bound the coherent full high-spin kinetic term by a vanishing
quantity, or show vanishing of either outer term separately.
These trace-norm bounds do not close the physical Ward endpoint:
the original full sources must be identified at their correct
scale and their actual signed wedge still bounded from below.
