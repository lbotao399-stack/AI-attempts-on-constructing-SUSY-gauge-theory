# Matching the actual odd October ratio and a polynomial gauge tube

Task: october-route-w5-soul-step, Issue #119, bounded C15/C17 supplier.
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, coordinating
agent. Written analytic proof, with separately attributed AI scope review.
Date: 25 November 2026 (Asia/Shanghai).

## Existing notation and immutable inputs

Use exactly the general odd ratio \(L\ge3\), centered cells \(B(X)\), all-shortest-path
average \(Q\), Wilson operator \(D_W(m)\), \(C_f,C_c\), \(B_L\), and
\(L_{\rm op}=D_W(m)+bQ^TQ\) in [recovery note 15][n15]. Here \(b=1\).
The constant \(\gamma\) is the positive accretivity margin already used in
the [W2 gap proof][gap]. The complete original source rows \(F\), source
generators \(\eta\), retained field \(\chi\), interaction \(W\), and normalized
Gaussian expectation are those in [W2's complete-source identity][sources].
No spin, colour, source, or interaction coefficient is removed.

The geometric ratio is the actual October StepData.patch.L.val in
[Block.lean][block], and not an automatic replacement by three.
Calendar.op, Calendar.Fits.sameFactor, and the odd/large block conditions
in [History.lean][history] and [Scale.lean][scale] require this matching.
The statements below are for a bare Wilson input at one such ratio.
They do not identify a later generated quadratic operator with \(D_W\).

## 1. Physical dilation at the selected ratio

The existing four-dimensional fermion has its original physical dimension
\(3/2\). Because the centered average has coefficient \(L^{-2}\) on each
of the \(L^4\) sites, its physical mean is
\[
 L^{-1/2}Q\lambda
 =L^{-5/2}\sum_{x\in B(X)}\Pi(X\leftarrow x)\lambda(x).
 \tag{1}
\]
This is \(L^{3/2}\) times the ordinary transported average \(L^{-4}\sum_x\).
It is the ratio-\(L\) version of the physical dilation used in the
[canonical ratio-three block][canonical], not a new normalization.

To match note 15's explicitly unrescaled, \(b=1\) Gaussian, write its retained
variable as \(\sqrt L\,\chi\). Since there are \(12V_c\) retained coordinates,
the oriented Berezin differential acquires \(L^{-6V_c}\). The normalized
physical kernel is consequently
\[
 K(\chi,\lambda;U)
 =L^{-6V_c}
 \exp\left[-\frac L2
 \left(\chi-\frac{Q\lambda}{\sqrt L}\right)^TC_c
 \left(\chi-\frac{Q\lambda}{\sqrt L}\right)\right],
 \qquad \int d_{C_c}\chi\,K=1.
 \tag{2}
\]
Indeed translation invariance and the Pfaffian scaling identity give
\[
 \int d_{C_c}\chi\,K
 =L^{-6V_c}\frac{\operatorname{Pf}(LC_c)}
                         {\operatorname{Pf}(C_c)}
 =L^{-6V_c}L^{6V_c}=1.
 \tag{3}
\]
The original physical convention is recovered exactly at \(L=3\).
This construction is a single block with ratio \(L\); it is not silently
identified with a composition of ratio-three blocks, whose actual contact
matrix was proved separately in W2.

Expanding the exponent, with the original left source, gives
\[
\begin{aligned}
 &-\frac L2\left(\chi-\frac{Q\lambda}{\sqrt L}\right)^TC_c
              \left(\chi-\frac{Q\lambda}{\sqrt L}\right)
   -\frac12\lambda^TC_fD_W\lambda+\eta^TF\lambda\\
 &=-\frac L2\chi^TC_c\chi
   -\frac12\lambda^TC_fL_{\rm op}\lambda
   +\sqrt L\,\lambda^TQ^TC_c\chi-\lambda^TF^T\eta .
\end{aligned}
\tag{4}
\]
The fine-variable translation is
\[
 \lambda=\lambda'
   +\sqrt L\,L_{\rm op}^{-1}Q^T\chi
   -L_{\rm op}^{-1}C_f^{-1}F^T\eta .
 \tag{5}
\]
The three constant terms produced by (4) and (5) are
\[
 \frac L2\chi^TC_cQL_{\rm op}^{-1}Q^T\chi,\qquad
 \sqrt L\,\eta^TFL_{\rm op}^{-1}Q^T\chi,\qquad
 -\frac12\eta^TFL_{\rm op}^{-1}C_f^{-1}F^T\eta .
 \tag{6}
\]
For example, the mixed term uses
\(L_{\rm op}^TC_f=C_fL_{\rm op}\) and anticommutation of \(\chi,\eta\);
it is the sum of the two half-cross terms in the quadratic completion.
Thus the full identity is
\[
\begin{aligned}
 &\int d_{C_f}\lambda\,K(\chi,\lambda;U)
 e^{-\lambda^TC_fD_W\lambda/2+\eta^TF\lambda-W(U,\lambda;\eta,J)}
 \\
 &=L^{-6V_c}
 \frac{\operatorname{Pf}(C_fL_{\rm op})}{\operatorname{Pf}(C_f)}
 \exp\left[
 -\frac L2\chi^TC_c(1-QL_{\rm op}^{-1}Q^T)\chi
 +\sqrt L\,\eta^TFL_{\rm op}^{-1}Q^T\chi
 -\frac12\eta^TFL_{\rm op}^{-1}C_f^{-1}F^T\eta\right]
 \\
 &\quad\times
 \left\langle
 e^{-W\left(U,\lambda'+\sqrt L\,L_{\rm op}^{-1}Q^T\chi
             -L_{\rm op}^{-1}C_f^{-1}F^T\eta;\eta,J\right)}
 \right\rangle_{L_{\rm op}} .
\end{aligned}
\tag{7}
\]
Here \(J\) denotes the unchanged external source family used by W5.
All coefficients of that family remain. Formula (7) holds coefficient by
coefficient in the complete even algebra. It requires only the inverse of
the actual fluctuation operator, not a physical \(D_W^{-1}\).
The extensive prefactor, the original-source contact, and all shifted
interaction coefficients are retained.

Note 15 denotes the *unrescaled* Schur operator by
\(D'=1-QL_{\rm op}^{-1}Q^T\). Its physical quadratic operator in (7)
is exactly \(LD'\). These two meanings are not interchanged.

## 2. The actual mass window for every odd ratio

The all-compact covariant Poincare estimate in note 15 is
\[
 \|\psi\|^2\le\|Q\psi\|^2+
 \frac{L^3(L^2-1)}8\sum_{\mu=0}^3\|(T_\mu-1)\psi\|^2 .
 \tag{8}
\]
For clarity, its endpoint count is
\[
 L^3\sum_{j=1}^{(L-1)/2}j
 =\frac{L^3}{2}\frac{L-1}{2}\frac{L+1}{2}
 =\frac{L^3(L^2-1)}8 .
 \tag{9}
\]
For each monotone shortest path, Cauchy--Schwarz supplies its length and
the probability of a specified step in direction \(\mu\) is at most the
number of steps in that direction divided by the path length. This
cancels that length before (9) is summed. Every internal link belongs
to exactly one centered cell. These are the hypotheses of the inherited
proof; the thermal sign is orthogonal and does not change it.

Choose the explicit window and margin
\[
 |m|\le\frac{2}{L^3(L^2-1)},\qquad
 \gamma=\frac{2}{L^3(L^2-1)}.
 \tag{10}
\]
The Hermitian part expands as
\[
\begin{aligned}
 \operatorname{Re}\langle\psi,L_{\rm op}\psi\rangle
 &=m\|\psi\|^2+\frac12\sum_\mu\|(T_\mu-1)\psi\|^2+\|Q\psi\|^2\\
 &\ge\left(m+\frac4{L^3(L^2-1)}\right)\|\psi\|^2\\
 &\ge\gamma\|\psi\|^2.
\end{aligned}
\tag{11}
\]
Consequently
\[
 \|L_{\rm op}^{-1}\|\le\frac1\gamma
   =\frac{L^3(L^2-1)}2,\qquad
 \|L_{\rm op}\|\le9+|m|<10.
 \tag{12}
\]
The inherited quaternionic reality and the accretive homotopy from the
identity prove
\[
 L^{-6V_c}\frac{\operatorname{Pf}(C_fL_{\rm op})}
                    {\operatorname{Pf}(C_f)}>0 .
 \tag{13}
\]
This is the Gaussian body factor in (7). With an interaction, its further
factor \(\langle e^{-W(U,\lambda';0,0)}\rangle_{L_{\rm op}}\) still needs
the complete W5 connected-logarithm hypotheses. Positivity in (13)
does not prove that interacting input condition.

## 3. A polynomial, volume-independent complex tube

The raw \(Q\) uses paths of length at most \(2(L-1)\).
Complexify adjoint links in \(\mathrm{SO}(3,\mathbb C)\), keeping the
original seam signs and replacing reverse links by algebraic inverses.
Assume the error of every oriented link from its compact background has
operator norm at most \(\epsilon\). The reverse orientation is included
in this assumption. Transpose, not conjugate transpose, is used in the
holomorphic \(Q(z)^TQ(z)\).

Telescoping each path and using row Cauchy--Schwarz with
\(L^{-2}\sqrt{L^4}=1\) gives
\[
\begin{aligned}
 \|Q(z)\|&\le(1+\epsilon)^{2(L-1)},\\
 \|Q(z)-Q\|&\le(1+\epsilon)^{2(L-1)}-1,\\
 \|Q(z)^TQ(z)-Q^TQ\|
 &\le\big((1+\epsilon)^{2(L-1)}-1\big)
        \big((1+\epsilon)^{2(L-1)}+1\big)\\
 &=(1+\epsilon)^{4(L-1)}-1 .
\end{aligned}
\tag{14}
\]
Each of the eight Wilson hopping terms has perturbation norm at most
\(\epsilon\), so
\[
 \|L_{\rm op}(z)-L_{\rm op}\|
 \le8\epsilon+(1+\epsilon)^{4(L-1)}-1 .
 \tag{15}
\]
If \(4(L-1)\epsilon\le1/2\), the binomial coefficients give the explicit
bound
\[
\begin{aligned}
 (1+\epsilon)^{4(L-1)}-1
 &=\sum_{j=1}^{4(L-1)}
   {4(L-1)\choose j}\epsilon^j\\
 &\le\sum_{j=1}^{4(L-1)}(4(L-1)\epsilon)^j\\
 &\le\frac{4(L-1)\epsilon}{1-4(L-1)\epsilon}
 \le8(L-1)\epsilon .
\end{aligned}
\tag{16}
\]
Here the geometric comparison uses a finite binomial expansion before
extending a positive sum. Equations (15)--(16) yield \(8L\epsilon\).

Since \(0<\gamma\le1/108<1\), the choice
\[
 \epsilon\le\frac{\gamma}{16L}
 =\frac1{8L^4(L^2-1)}
 \tag{17}
\]
implies \(4(L-1)\epsilon<1/2\), and then
\[
 \|L_{\rm op}(z)-L_{\rm op}\|\le\gamma/2,\qquad
 \|L_{\rm op}(z)^{-1}\|\le2/\gamma .
 \tag{18}
\]
The last inequality follows from
\[
 L_{\rm op}(z)^{-1}
 =\sum_{j=0}^\infty
   \big[-L_{\rm op}^{-1}(L_{\rm op}(z)-L_{\rm op})\big]^j
   L_{\rm op}^{-1},
 \qquad
 \sum_{j=0}^\infty2^{-j}=2 .
 \tag{19}
\]
Thus the allowed link tube is polynomial in the selected block ratio.
It is larger than the sufficient ratio-three tube previously obtained
by bounding all binomial coefficients by \(2^8-1\); the older proof and
its admitted domain remain valid.

For the grouped-power construction, reserve half this link radius:
\(\epsilon\le\gamma/(32L)\). Then (15) is at most \(\gamma/4\).
Using the same \(T\) and \(\rho\) as the W2 construction, now with
\(T=1-\gamma L_{\rm op}/100\), gives
\[
\begin{aligned}
 \|T\psi\|^2
 &\le\left(1-\frac{2\gamma^2}{100}
             +\frac{100\gamma^2}{10000}\right)\|\psi\|^2
  =\left(1-\frac{\gamma^2}{100}\right)\|\psi\|^2,\\
 \|T(z)\|
 &\le1-\frac{\gamma^2}{200}
       +\frac{\gamma}{100}\frac{\gamma}{4}
  =1-\frac{\gamma^2}{400}=\rho<1,\\
 L_{\rm op}(z)^{-1}&=\frac{\gamma}{100}\sum_{j=0}^\infty T(z)^j .
\end{aligned}
\tag{20}
\]
At \(L=3\), these are exactly \(T=1-L_{\rm op}/10800\) and
\(\rho=1-1/4665600\) used in the earlier closed-word proof.

## 4. What this supplies to the actual October step

The [open-word supplier](operator/open_covariance_supplier.md) can use
(20) with cell side \(L\), choosing its grouping integer
\(s=\lfloor(2B+1)/(4L)\rfloor\), so \(2Ls\le B\).
The actual conditional-law calculus applies to the same StepData
ratio \(L\). Formula (7) identifies exactly the operator and all source
contacts to be inserted in that law. Neither a flat-field replacement
nor a ratio-three calendar is needed for these bare one-step identities.

This matching does not prove the quantitative calendar conditions.
In particular \(\gamma\) in (10) depends on \(L\), and (20) requires the
actual support reserve \(81e^\kappa\rho^s<1\) before an October weighted
sum is concluded. The source's choice order for stage parameters,
block ratios, thresholds and periods remains binding. Later generated
operators must satisfy their own hypotheses. The physical critical
trajectory has not been shown to stay in the window (10).

The complete first-step input is now concrete, but the chart-activity
identity and its physical invoices, full conditional connected decay,
and repeated next-input closure are separate remaining estimates.
No whole B08, C14, C15 or C17 criterion is closed by this note.

[n15]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17afe8b9a789252b287ff4faab11af546ad16052/n1/research/october_recovery_20261125/15_majorana_block.md
[gap]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/uniform_block/gap_decay_and_calendar.md
[sources]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/body_soul/reality_and_complete_sources.md
[canonical]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/82be13a88f2fc0b8f30fa39f2201da0fc538b63f/n1/research/stage30_20261124/wilson/exact_blocking.md
[block]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean
[history]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean
[scale]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Scale.lean

