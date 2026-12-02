# Original-clock magnetic heavy residual and the complete density term

2 December 2026. Task cliff40-16, Issue 150, original Wilson--Majorana
B08.3.3. Human operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro,
`/root/transverse_density`. This note supplies an exact magnetic
companion to the complete electric density-transfer calculation. It
does not prove an initial transverse smallness estimate or a score
increase.

## 1. Original operators and clock

Use the original complete transfer \(T\), its entire coherent source
map, and the canonically normalized gluino \(\widehat\lambda_\kappa\).
All four original output spinor positions remain. The complete
magnetic primitive is the existing coherent insertion
\[
 \widehat{\chi^B}_\kappa
 =\sum_{x,j}\gamma(F^{B,j}(x))\widehat\lambda_\kappa^j(x),
 \qquad
 T_{\chi^B}^{(2)}=T\widehat{\chi^B}_\kappa T .
 \tag{1}
\]
Here \(\gamma(F^{B,j})\) means the original Clifford curvature
coefficient with its three spatial clover planes, including every
leaf; the superscript \(B\) records the existing magnetic part of the
current. It commutes with \(\gamma_0\). Its scalar gauge coefficients
commute with the full local density \(M_g=(vF_\kappa)^{1/2}\).
No operation on spinor subspaces is used below.

The original four-step centered derivative and centered padding are
\[
 T_{\partial_0^c\chi^B}^{(4)}
 =\frac12[T^2,T_{\chi^B}^{(2)}],
 \qquad
 T_{\chi^B,\mathrm{padded}}^{(4)}
 =T T_{\chi^B}^{(2)}T .
 \tag{2}
\]
The outer arcs remain \((t-4)/2\) and \((N-t-4)/2\), with
\(t=N/3\), \(3\mid N\), \(N\ge36\). Expanding a four-step mark below
does not replace those arcs or redefine the Ward weights.

## 2. Exact full-spinor factorization

At \(m=-1/2\), the two complete Gaussian one-step identities in
[the density-transfer theorem][density], equation (12), combine into
the single full-spinor expression
\[
 \frac14\{T,\widehat\lambda_\kappa\}
 -\frac34\gamma_0[T,\widehat\lambda_\kappa].
 \tag{3}
\]
This is exactly their entire rooted spatial Wilson/pairing column.
In the native convention it retains the original creator order with
\(T\) on its left and the original annihilator order with \(T\) on its
right. Thus it contains every \(W_s\) and \(A_{\rm can}\) term of that
theorem. Equation (3) is not asserted to vanish.

Distribute the original full magnetic coefficient before applying
either one-step identity. The exact product rule is
\[
\begin{aligned}
 &\frac14\{T,\widehat{\chi^B}_\kappa\}
       -\frac34\gamma_0[T,\widehat{\chi^B}_\kappa]\\
 ={}&\sum_{x,j}\gamma(F^{B,j}(x))
       \left[\frac14\{T,\widehat\lambda_\kappa^j(x)\}
             -\frac34\gamma_0[T,\widehat\lambda_\kappa^j(x)]\right]\\
 &+\sum_{x,j}
     \left(\frac14 I-\frac34\gamma_0\right)
       [T,\gamma(F^{B,j}(x))]\widehat\lambda_\kappa^j(x).
\end{aligned}
\tag{4}
\]
The second line keeps the entire spatial Gaussian column. The last
line is the complete transported-curvature contribution.

Commutators and anticommutators by the same \(T\) commute as maps.
Their exact products obey
\[
 \{T,[T,\widehat{\chi^B}_\kappa]\}
 =[T,\{T,\widehat{\chi^B}_\kappa\}]
 =[T^2,\widehat{\chi^B}_\kappa],
\tag{5}
\]
\[
 \{T,\{T,\widehat{\chi^B}_\kappa\}\}
 -[T,[T,\widehat{\chi^B}_\kappa]]
 =4T\widehat{\chi^B}_\kappa T .
\tag{6}
\]
Since \(\gamma_0^2=I\), equations (5)--(6) give the complete identity
\[
\begin{aligned}
 &T_{\partial_0^c\chi^B}^{(4)}
       -\frac34\gamma_0T_{\chi^B,\mathrm{padded}}^{(4)}\\
 ={}&T\Bigg[
 -\frac34\gamma_0
   \left\{T,\frac14\{T,\widehat{\chi^B}_\kappa\}
                   -\frac34\gamma_0[T,\widehat{\chi^B}_\kappa]\right\}\\
 &\hspace{12mm}
 -\frac14
   \left[T,\frac14\{T,\widehat{\chi^B}_\kappa\}
                   -\frac34\gamma_0[T,\widehat{\chi^B}_\kappa]\right]
 \Bigg]T .
\end{aligned}
\tag{7}
\]
The coefficient of \([T^2,\widehat{\chi^B}_\kappa]\) after
multiplication is \(9/16-1/16=1/2\). The remaining terms are
\(-3\gamma_0/16\) times (6), giving exactly
\(-3\gamma_0T\widehat{\chi^B}_\kappa T/4\).
This proves the sign and all three neighboring placements.

Equation (7), with (4) substituted before estimation, is the magnetic
counterpart of equations (19)--(20) of [the electric theorem][density].
It contains no inverse transfer, finite state restriction, or
replacement of an original source.

## 3. Exact curvature difference across the original Wilson kernel

For each original magnetic coefficient, the full transfer
factorization gives
\[
 [T,\gamma(F^{B,j}(x))]
 =(2\kappa)^{-6N^3}M_g
       [K,\gamma(F^{B,j}(x))]M_g .
 \tag{8}
\]
In particular its entire kernel is
\[
\begin{aligned}
 &[K,\gamma(F^{B,j}(x))](U,V)\\
 &\qquad=K(U,V)
    [\gamma(F^{B,j}(x;V))-\gamma(F^{B,j}(x;U))].
\end{aligned}
\tag{9}
\]
Both arguments carry all original spatial links. Every clover path
and its original color base point remains. The full \(M_g\) factors
in (8) contain the original Majorana density.

The electric formula contains the original complete derivative
\(M_g^{-1}(D(vF_\kappa))M_g^{-1}\), both coherent orders, and their
rooted spatial remainder. Equations (8)--(9) do not identify that
density derivative with a magnetic multiplication coefficient.
Turning (9) into Haar derivatives requires the complete ordered link
product rule, including differentiated coherent rows and its
quadratic remainder. The exact color-traced rule already contains
all four score-source orders and all differentiated linear/cubic
terms; none disappears by (7).

## 4. A same-clock upper form, with its unpaid input explicit

Keep the original positive reader matrix
\(G_+I+(\partial_0^c c_1)\gamma_0\), under the stated condition
\(G_+>|\partial_0^c c_1|\). The inherited two-arc norm includes the
factor \(1/(N^3Z_N)\) and all four outputs.

On a complete ordered transfer pair, the last operation inside the
outer \(T\)'s in (7) has full-spinor multiplier
\[
 -\frac34\gamma_0(\lambda_r+\lambda_s)
 -\frac14(\lambda_r-\lambda_s)I .
 \tag{10}
\]
Its modulus is at most
\[
 \max\{\lambda_r+\lambda_s/2,\lambda_r/2+\lambda_s\}
 \le\frac32\|T\|.
 \tag{11}
\]
It commutes with the original reader matrix. Consequently the actual
same-clock bound is
\[
\begin{aligned}
 &\left\|\partial_0^c\chi^B-\frac34\gamma_0\chi^B
                     \right\|_{t,\,G_+I+(\partial_0^c c_1)\gamma_0}\\
 &\le\frac32\|T\|\Bigg[
 \frac1{N^3Z_N}\sum_a\left\|
  \sqrt{G_+I+(\partial_0^c c_1)\gamma_0}\,
  T^{(t-2)/2}\\
 &\hspace{16mm}\times
 \left(\frac14\{T,\widehat{\chi^B}_\kappa\}
       -\frac34\gamma_0[T,\widehat{\chi^B}_\kappa]\right)_a
 T^{(N-t-2)/2}\right\|_2^2
 \Bigg]^{1/2}.
\end{aligned}
\tag{12}
\]
The right side is precisely the original-arcs first-step defect from
(4). Its two complete terms must be estimated together. This bound
does not compare it with the current or move it to an outer cut.
The factor \(3/2\) in (11) is sharp as a universal full-spinor
multiplier bound.

The quadratic form in (12) is finite at each allowed cutoff:
the complete magnetic primitive is bounded; its commutators with
the bounded transfer are bounded; and the unchanged positive arcs
give the same trace-class products as the inherited source theorem.
Thus (12) is a genuine initial form bound, but not the
current-relative smallness required for the requested sign.

## 5. What the exact null reader removes

In the original reader matrix, the complete derivative is exactly
orthogonal to \(\gamma_0\chi\):
\[
 \left\langle\partial_0^c\chi,
 [G_+I+(\partial_0^c c_1)\gamma_0]\gamma_0\chi
 \right\rangle_t
 =G_+(\partial_0^c c_1)
  +(\partial_0^c c_1)(-G_+)=0 .
 \tag{13}
\]
Therefore adding a scalar multiple of this full null reader leaves
the original Ward numerator unchanged. The two exact representatives
of the complete residual are
\[
\begin{aligned}
 &\partial_0^c\chi+\frac34\gamma_0(\chi^E-\chi^B)
                      +\frac34\gamma_0\chi
   =\partial_0^c\chi+\frac32\gamma_0\chi^E,\\
 &\partial_0^c\chi+\frac34\gamma_0(\chi^E-\chi^B)
                      -\frac34\gamma_0\chi
   =\partial_0^c\chi-\frac32\gamma_0\chi^B .
\end{aligned}
\tag{14}
\]
This operation retains the original complete sources and their
independently integrated readers. It neither changes the weight nor
associates a different time with the residual.

Equation (14) removes exactly a scalar multiple of the full current
reader. The complete density-force multiplier in the electric theorem
is instead a nonconstant function of the ordered transfer pair, with
the two distinct coherent spatial remainders. Its contraction bound
does not make that source a scalar multiple of \(\gamma_0\chi\).
The joint transverse estimate must use (4), the entire electric
formula, and their coherent interference before any claim of
smallness.

**Unproved:** a bound for that whole transverse residual below the
required derivative-current scale at
\(m=-1/2,\ \beta=4\log N,\ t=N/3\). No sign or score claim is made.

## Exact replay and immutable source meanings

The adjacent verifier expands the full noncommutative expressions
in (4)--(7), retaining the temporal gamma involution algebraically,
and checks (10)--(11) with exact rational arithmetic. These are
universal algebra checks, not a gauge-integral quadrature.

The author replay passed **825 exact assertions**, including the byte
length, SHA-256 and Git blob identity of all five immutable source
files in `original_clock_magnetic_sources.json`. Run:

```sh
python3 -I -B verify_original_clock_magnetic_residual.py \
  --source-cache /absolute/path/to/source-cache \
  --output original_clock_magnetic_residual_receipt.json
```

- [Complete density-transfer identities][density], commit
  `adc7d29c6d646b400995891e069f0dcb967f2a25`, Git blob
  `4f815b2979b61e060ebbb6e5665692b1b1a53fe1`.
- Original source-plane primitive, commit
  `050f5b88d1eb30f87de9e3dfc267c3a875352836`,
  `negative_mass_source_plane_coercivity.md`, Git blob
  `2a8f3caa952f006a14ecb0e413dc485b4f856846`.
- Original derivative order and full source adjunction, commit
  `44c5c6d2a17620f9c2dc56019b0b56c15bcdac04`,
  `temporal_source_transport/complete_temporal_source_padding.md`.
- Original reader cancellation, commit
  `e29f4c008f45ef84958ac43ecf7689e26127646a`,
  `gram_changed_source_20261202/residual_gram_ward_orientation.md`,
  Git blob `a70cf20098b6fcba78c3d0688e1edb5530cc73e0`.
- Complete original color-traced product rule, commit
  `7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`,
  `n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/current/additive_sources/complete_color_traced_remainder.md`,
  Git blob `82d971e5d800ed2eab2121ef6b3b9adf6c194d92`.

[density]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/adc7d29c6d646b400995891e069f0dcb967f2a25/n1/research/november_b08_ward_sign_20261202/complete_density_transfer_identity.md
