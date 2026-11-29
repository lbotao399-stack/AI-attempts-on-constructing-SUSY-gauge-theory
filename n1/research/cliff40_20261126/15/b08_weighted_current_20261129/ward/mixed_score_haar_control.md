# Retained-transfer mixed centered-score and Haar control

29 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/ward_cancellation`.
Task `cliff40-15`, Issue 149, original Wilson--Majorana B08.3.
Scientific input: `b9166c73bd3c4f1504f9ae9967b56086e67c199f`.

The complete local centered score followed by the entire three-color
Haar row has a bounded composition with the retained transfer
half-power. Its squared norm is bounded by an explicit constant
times \(\|T\|_{\rm kin}/\beta\). The unchanged full-current column
can be inserted in exactly that order. This does not reorder the
one-gluino-density insertions in the original electric remainder.

The new centered-score inequality is due to `/root/weighted_source`.
The local density envelope and the logarithmic derivation of the
mixed bound in sections 1--2 were supplied by `/root/moment_control`.
The author independently checked their combination and constants,
proved the exact radial-kernel estimates in section 3, and retained
the actual full-current placement in section 4. These contributions
are recorded once, not as multiple independent scientific results.

## 1. Exact imported positive forms

Use the original kinetic transfer and signed mass interval,

\[
T=K^{1/2}vF_m^{\rm can}K^{1/2},\qquad
|m|\le\frac1{2592},\qquad\beta\ge4.
\tag{1}
\]

The new local comparison [1, equation (11)] is the full kinematic
operator inequality

\[
\frac{T}{\|T\|_{\rm kin}}
\le6^{3/2}e^{6\pi/(1+m)}\frac{K_e}{\lambda_0}.
\tag{2}
\]

The identities on every other link and on the complete Fock space
are understood in this original one-bond operator. Its full spectrum
is \(\lambda_n=2e^{-\beta}I_{n+1}(\beta)/\beta\), \(n\ge0\).
The original left/right normalization gives the common complete
Casimir and its eigenvalue,

\[
-\sum_{j=1}^3(L_e^j)^2=-\sum_{j=1}^3(R_e^j)^2,
\qquad \frac{n(n+2)}4.
\tag{3}
\]

The inherited Bessel lower bound and the new all-label score bound
[2, equation (13)] are

\[
\log\frac{\lambda_0}{\lambda_n}
\ge\frac{n(n+1)}{2(\beta+n)},
\qquad
0\le\partial_\beta\log\frac{\lambda_n}{\lambda_0}
\le\frac{\log(\lambda_0/\lambda_n)}{\beta\log2}.
\tag{4}
\]

These statements hold for every original representation and its
entire multiplicity. The score in (4) is exactly the centered
one-bond operator in the original electric identity, not a sum
of scores from other links.

## 2. The full mixed bound and its exact constant

For every integer \(1\le n\le\beta\), equation (4) gives

\[
\frac{n(n+2)}4
\le\frac38n(n+1)
\le\frac{3\beta}2\log\frac{\lambda_0}{\lambda_n}.
\tag{5}
\]

For every integer \(n\ge\beta\), the same inequality gives

\[
\log\frac{\lambda_0}{\lambda_n}\ge\frac{n+1}4,
\qquad
\frac{n(n+2)}4
\le\frac{(n+1)^2}4
\le4\left(\log\frac{\lambda_0}{\lambda_n}\right)^2.
\tag{6}
\]

Together (5)--(6) cover every nonzero original label, including
either value at their shared boundary. At zero both the score and
the Casimir vanish. The exact scalar maxima

\[
\sup_{x\ge0}x^3e^{-x}=\frac{27}{e^3},
\qquad
\sup_{x\ge0}x^4e^{-x}=\frac{256}{e^4}
\tag{7}
\]

therefore prove the following bound on the complete sequence:

\[
\begin{aligned}
&\sup_{n\ge0}\frac{\lambda_n}{\lambda_0}
\left(\partial_\beta\log\frac{\lambda_n}{\lambda_0}\right)^2
\frac{n(n+2)}4\\
&\qquad\le\frac1{\beta^2(\log2)^2}
\max\left(\frac{81\beta}{2e^3},\frac{1024}{e^4}\right)
\le\frac{256}{e^4\beta(\log2)^2}.
\end{aligned}
\tag{8}
\]

The last comparison uses \(\beta\ge4\) and
\(81e/2<243/2<256\). The letter \(e\) in these exponential
constants is Euler's number; the subscript \(e\) on a gauge
operator remains the original bond. No representation is removed
from (8).

Congruence of the complete operator inequality (2), followed by
the sum of all three original colors, yields for every smooth full
kinematic gauge/Fock input \(f\)

\[
\boxed{\begin{aligned}
&\sum_{j=1}^3\left\|
T^{1/2}\left[\partial_\beta^{(e)}\log K
-(\partial_\beta\log\lambda_0)I\right]L_e^j f
\right\|^2\\
&\qquad\le
\frac{256\,6^{3/2}e^{6\pi/(1+m)}}
 {e^4\beta(\log2)^2}
\|T\|_{\rm kin}\|f\|^2.
\end{aligned}}
\tag{9}
\]

The score, the original one-bond convolution and its left/right
generators commute with one another. The transfer does not need
to commute with any of them. In detail, the right side of the
congruence before taking its supremum is the quadratic form of

\[
6^{3/2}e^{6\pi/(1+m)}\|T\|_{\rm kin}
\frac{K_e}{\lambda_0}
\left[\partial_\beta^{(e)}\log K
-(\partial_\beta\log\lambda_0)I\right]^2
\left[-\sum_{j=1}^3(L_e^j)^2\right].
\tag{10}
\]

Equation (8) bounds (10). The same proof gives (9) with the three
full right generators. It therefore also applies to the incoming
bond with that bond's own centered score. All charged intermediate
outputs stay in the full kinematic space. Equation (9) extends by
continuity to a bounded column operator on every full input.

## 3. Independent exact radial-kernel angular moments

The following calculation is independent of the logarithmic bound
in (4) and holds for every \(\beta>0\). Use the original radial
variable \(x=1-\cos\theta\), \(0\le x\le2\), already used in [1].
The normalized Haar integral is

\[
\lambda_0(\beta)=\frac2\pi\int_0^2
e^{-\beta x}\sqrt{x(2-x)}\,dx.
\tag{11}
\]

The original generator normalization gives, on radial functions,

\[
\sum_{j=1}^3(L_e^j)^2
=\frac14\left[x(2-x)\frac{d^2}{dx^2}
+3(1-x)\frac d{dx}\right].
\tag{12}
\]

Direct differentiation of the entire Wilson kernel gives

\[
\left[-\sum_j(L_e^j)^2\right]e^{-\beta x}
=\frac14\left[3\beta(1-x)-\beta^2x(2-x)\right]e^{-\beta x},
\tag{13}
\]

\[
\begin{aligned}
\left[-\sum_j(L_e^j)^2\right]^2e^{-\beta x}
=\frac1{16}\Bigl[&\beta^4x^2(2-x)^2
-10\beta^3(1-x)x(2-x)\\
&+\beta^2\bigl(23(1-x)^2-8\bigr)
+9\beta(1-x)\Bigr]e^{-\beta x}.
\end{aligned}
\tag{14}
\]

Integrate the derivatives of
\(x^{3/2}(2-x)^{1/2}e^{-\beta x}\) and
\(x^{5/2}(2-x)^{1/2}e^{-\beta x}\). Each function vanishes at
both endpoints and has an integrable derivative. The resulting
inequalities are

\[
\frac{\displaystyle\int_0^2x e^{-\beta x}\sqrt{x(2-x)}\,dx}
 {\displaystyle\int_0^2 e^{-\beta x}\sqrt{x(2-x)}\,dx}
\le\frac3{2\beta},
\quad
\frac{\displaystyle\int_0^2x^2 e^{-\beta x}\sqrt{x(2-x)}\,dx}
 {\displaystyle\int_0^2 e^{-\beta x}\sqrt{x(2-x)}\,dx}
\le\frac{15}{4\beta^2}.
\tag{15}
\]

On the complete interval,
\(|1-x|\le1\), \(x(2-x)\le2x\),
\(x^2(2-x)^2\le4x^2\), and
\(|23(1-x)^2-8|\le15\). The convolution Schur bound on the
absolute values of (13)--(14) therefore gives

\[
\boxed{
\sup_{n\ge0}\frac{\lambda_n}{\lambda_0}\frac{n(n+2)}4
\le\frac{3\beta}{2},
\qquad
\sup_{n\ge0}\frac{\lambda_n}{\lambda_0}
\left(\frac{n(n+2)}4\right)^2
\le\frac{60\beta^2+9\beta}{16}.
}
\tag{16}
\]

For the second bound the four polynomial contributions are exactly

\[
\frac1{16}
\left[15\beta^2+30\beta^2+15\beta^2+9\beta\right]
=\frac{60\beta^2+9\beta}{16}.
\tag{17}
\]

Operator positivity here is the positivity of the complete
convolution spectrum multiplied by the nonnegative Casimir or its
square. No positivity is asserted for the differentiated kernel
itself. The bounds (16) extend over all representations because the
Schur estimate applies to the full kernel, not to a finite character
sum. They do not replace the sharper mixed estimate (8).

## 4. Unchanged complete-current column and running family

The original column, including both electric and magnetic terms and
all four output spinors, has the exact norm

\[
\sum_a\left\|
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2=N^3Z_Nc_2(t)>0,
\quad t=N/3,\quad3\mid N,\quad N\ge36.
\tag{18}
\]

Apply the bounded full column operator (9) to (18), without changing
any transfer power. This proves

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a\sum_{j=1}^3
\left\|T^{1/2}
\left[\partial_\beta^{(e)}\log K
-(\partial_\beta\log\lambda_0)I\right]L_e^j
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2}
 {\|T\|_{\rm kin}N^3Z_Nc_2(t)}\\
&\qquad\le
\frac{256\,6^{3/2}e^{6\pi/(1+m)}}
 {e^4\beta(\log2)^2}.
\end{aligned}}
\tag{19}
\]

Every physical input is included in the Hilbert--Schmidt sum; every
charged intermediate output is included in its kinematic output norm.
The right-generator version has the same denominator and constant.

At the unchanged coupling \(\beta=4\log N\), the bound in (19) is
exactly

\[
\frac{64\,6^{3/2}e^{6\pi/(1+m)}}
 {e^4(\log2)^2\log N}\longrightarrow0.
\tag{20}
\]

The limit is uniform on the original signed cap because
\(1/(1+m)\le2592/2591\). The retained \(T^{1/2}\) and
\(\|T\|_{\rm kin}\) are part of (19), not removable factors.

The actual electric identity instead has terms such as

\[
T^{1/2}
\left[\partial_\beta^{(e)}\log K
-(\partial_\beta\log\lambda_0)I\right]
\left[K^{1/2}vF_m^{\rm can}[\lambda_b^j(x)]K^{1/2}\right]
L_e^jT^{1/2},
\tag{21}
\]

with its original spinor and space sums and the other three score
orders. The middle source in (21) cannot be commuted away to obtain
(19). The mixed symmetric-density and centered-score combination
must still be controlled at its actual placement. Neither (9),
(16), nor (19) establishes a physical numerator sign, an admissible
mass sequence, or an additional scoring leaf.

## Sources and exact validation

1. `../moments/weighted_local_transport.md`, equations (3)--(11):
   new local density envelope and unchanged Wilson kernel.
2. `../source/sharper_centered_score_form.md`, equations (2)--(14):
   new complete centered-score inequality by `/root/weighted_source`.
3. `../moments/weighted_score_and_haar_forms.md`, equations (3)--(7):
   full Casimir normalization and logarithmic case calculation by
   `/root/moment_control`, who supplied the mixed bound (8).
4. `../../b08_current_transport_20261129/exact_kinetic_placement.md`,
   equations (10)--(13): original source orders and denominator.
5. `../../b08_complete_current_energy_20261128/current/local_haar_current_transport.md`:
   inherited all-label Bessel lower bound and generator normalization.

The adjacent exact checker verifies the independent radial
differentiations, moment constants, and mixed scalar coefficient
algebra. These finite checks supplement the full analytic proof;
they do not evaluate the interacting physical integral.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/ward_cancellation`.
