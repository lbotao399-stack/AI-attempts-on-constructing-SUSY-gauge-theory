# A wider negative-mass interval with the original signed normalization

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Actual AI system: ChatGPT, GPT-6 Astra Pro.
Input: c8445b5a2f305f4a6599b312748db00fc878ce47, Issue149, PR166.

The finite-rank/all-minor integration mechanism is by /root.
The tunable rare-event threshold and the wider interval used below
were proposed by /root/normalization; /root derived the explicit
finite conditions and conservative constants and wrote this proof.
Its separate analytic review is assigned to /root/scope_review,
who did not author this extension. These are internal AI contributions.

Use exactly the original notation and full physical source conventions
of [the integrated theorem](integrated_kinetic_comparison.md).
All gauge links, spinors, source degrees, kernels and thermal signs
remain. The denominator is the original signed \(Z_N(m,\beta,0)\).

## 1. General complete rank and the adjustable threshold

Keep
\[
0<u\le g^2/146279772979200,\quad r=1/1016064,\quad
\eta=N^4e^{-r/u^2},\quad b=m+u.
\]
Retain \(0<g\le1\), \(N>2\lceil u^{-1/2}\rceil+2\),
\(\eta\le1/4\), \(|m|\le1/2592\) and \(-u<m\le0\).
Only the degree-four interval is now relaxed.

The full [input heat count](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c8445b5a2f305f4a6599b312748db00fc878ce47/n1/research/cliff40_20261126/15/b08_kinetic_normalization/spectral/full_kinetic_degree_and_mass_roots.md)
gives, without removing any original coordinate,
\[
\begin{aligned}
\frac12\operatorname{rank}(|K+m|-(K+m))
&\le6e^2\left(1+N\sqrt{\frac{\pi|m|}{16}}\right)^4\\
&\le384+24N^4m^2.
\end{aligned}
\tag{1}
\]
The second inequality uses \(e^2<8\), \(\pi<4\) and
\((1+x)^4\le8(1+x^4)\) at \(x=N\sqrt{|m|}/2\).
At \(m=0\) the correction is exactly zero. Thus the exact same
Pfaffian expansion, bad-minor estimate and signed denominator bound give
\[
\boxed{\begin{aligned}
1\le{}&\frac1{Z_N(m,\beta,0)}\int e^{-\beta S_W/4}
\frac{\operatorname{Pf}(C[D_W(m)+|K+m|-(K+m)])}
 {\operatorname{Pf}C}\,dU\\
\le{}&1+\frac{\eta}{1-2\eta}
\sum_{j=1}^{\min(6N^4,\lfloor384+24N^4m^2\rfloor)}
\binom{12N^4}{2j}\left(\frac{2|m|}{b}\right)^j.
\end{aligned}}
\tag{2}
\]
The adjustable threshold is proved in
[the tunable-threshold supplement](../normalization/tunable_kinetic_threshold.md).
The conditional microbox probability decreases when \(u/g^2\) decreases,
and the same localization uses \(\lceil u^{-1/2}\rceil\).
Every original coordinate minor retains degree at most four in EACH
fundamental link. Its absolute-minor estimate is uniform in the number
and position of removed coordinates. Neither a nonpolynomial correction
nor a source-dependent density is inserted into that probability theorem.

## 2. Exact finite interval and finite admission conditions

For \(3\mid N\) and \(N\ge288\), choose
\[
u=\frac1{500N(\log N)^{1/4}},\qquad
-\frac1{1000N(\log N)^{1/4}}\le m\le0.
\tag{3}
\]
Assume the explicit conditions
\[
\begin{gathered}
\frac{146279772979200}{500N(\log N)^{1/4}}
 \le g^2\le1,\\
N>2\left\lceil\sqrt{500N(\log N)^{1/4}}\right\rceil+2,\\
N^4\exp\!\left[-\frac{250000}{1016064}
N^2\sqrt{\log N}\right]\le\frac14.
\end{gathered}
\tag{4}
\]
The original cap holds because \(N\ge288\) implies
\(1/[1000N(\log N)^{1/4}]<1/2592\). Also \(b\ge u/2>0\).
Every hypothesis of the adjustable-threshold all-minor theorem
is now supplied explicitly.

For EVERY mass in (3), the complete original-normalized comparison obeys
\[
\boxed{\begin{aligned}
0\le{}&\frac1{Z_N(m,\beta,0)}\int e^{-\beta S_W/4}
\frac{\operatorname{Pf}(C[D_W(m)+|K+m|-(K+m)])}
 {\operatorname{Pf}C}\,dU-1\\
\le{}&2N^{3462}\exp\!\left[-\frac18N^2\sqrt{\log N}\right].
\end{aligned}}
\tag{5}
\]

### Derivation of all constants

Since \(|m|\le u/2\) and \(b\ge u/2\),
\[
(12N^4)^2\frac{2|m|}{b}\le288N^8\le N^9.
\tag{6}
\]
The largest degree in (2) is at most
\[
384+\frac{24}{1000000}\frac{N^2}{\sqrt{\log N}}\le N^2.
\tag{7}
\]
The last inequality follows for \(N\ge288\) from \(\sqrt{\log N}>1\)
and \(384+24N^2/1000000\le N^2\). Using
\(\binom{12N^4}{2j}\le(12N^4)^{2j}\), at most \(N^2\) terms remain,
so the entire sum in (2) is bounded above by
\[
N^{3458}\exp\!\left[
\frac{216}{1000000}N^2\sqrt{\log N}\right].
\tag{8}
\]
Here \(3458=2+9\cdot384\) and \(216=9\cdot24\). The prefactor is
\[
\frac{\eta}{1-2\eta}
\le2N^4\exp\!\left[-\frac{250000}{1016064}
N^2\sqrt{\log N}\right].
\tag{9}
\]
The exact rational comparison is
\[
\frac{250000}{1016064}-\frac{216}{1000000}-\frac18
=\frac{119895049}{992250000}>0.
\tag{10}
\]
Multiply (8) and (9), use (10), and note \(3458+4=3462\).
This proves (5) at every finite regulator satisfying (3)--(4).
There is no pointwise logarithmic determinant step at a kernel.

## 3. All sources remain in the same estimate

The complete source theorem has the same good part
\[
1+\frac{1-\eta}{1-2\eta}
\left[\left(1+\frac{t\sup_U\|F(U)\|^2}{b}\right)^{\dim C_o/2}-1\right],
\tag{11}
\]
and its exact bad-part bound is the sum in equation (14) of the
main theorem, with upper limit replaced by
\[
\min\left(6N^4,
\left\lfloor384+24N^4m^2\right\rfloor+\frac{\dim C_o}{2}\right).
\tag{12}
\]
Assume, additionally,
\[
\frac{t\sup_U\|F(U)\|^2}{b}\le N,\qquad
384+\frac{24N^2}{1000000\sqrt{\log N}}
 +\frac{\dim C_o}{2}\le N^2.
\tag{13}
\]
Then that complete bad-part sum, including its normalization
prefactor, is bounded by
\[
\boxed{
2N^{3846+5\dim C_o}
\exp\!\left[-\frac18N^2\sqrt{\log N}\right].}
\tag{14}
\]
Indeed the single-factor bound is
\[
(12N^4)^2\frac{2|m|+t\sup_U\|F(U)\|^2}{b}
\le144N^8(N+2)\le288N^9\le N^{10}.
\tag{15}
\]
There are at most \(N^2\) terms. Combine the degree bound (12)
with (9), and use
\[
\begin{gathered}
3846=4+2+10\cdot384,\quad
5\dim C_o=10\cdot\frac{\dim C_o}{2},\quad 240=10\cdot24,\\
\frac{250000}{1016064}-\frac{240}{1000000}-\frac18
=\frac{23974247}{198450000}>0.
\end{gathered}
\tag{16}
\]
This proves (14) for the WHOLE finite exterior norm, not just its
vacuum or quadratic terms. All contact and kernel-saturation
coefficients are retained. Bounded gauge spectators and arbitrary
positive finite exterior radii use the precise rules in section 3
of the main theorem. Its integer-theta extension also applies,
with the ORIGINAL theta-dependent normalization and its stated disk.

## 4. Simultaneous running, parity balance and the physical boundary

For every fixed \(K_0>0\) on the original family
\(g_N^2=K_0/\log N\), all conditions (4) hold at every sufficiently
large required period. The first becomes
\[
\frac{N}{(\log N)^{3/4}}
\ge\frac{146279772979200}{500K_0},\qquad \log N\ge K_0.
\tag{17}
\]
The geometric condition follows since
\(\sqrt{500N(\log N)^{1/4}}/N\) tends to zero. The final condition
follows directly from its negative \(N^2\sqrt{\log N}\) exponent.

For every fixed finite complete output family with bounded
\(t\sup\|F\|^2/b\), conditions (13) eventually hold, the error (14)
tends to zero faster than every fixed inverse power of \(N\),
and (11) is uniformly bounded. If this source ratio tends to zero,
the complete normalized bound tends to one. The vacuum error (5)
has the same faster-than-every-power conclusion uniformly on (3).

The earlier exact positive-coefficient formula expresses the vacuum
cost as (even sum + odd sum)/(even sum - odd sum). Consequently, once
the explicit right side of (5) is at most three, this interval satisfies
\[
\frac{\text{even sum}+\text{odd sum}}
     {\text{even sum}-\text{odd sum}}\le4,\qquad
5\,\text{odd sum}\le3\,\text{even sum}.
\tag{18}
\]
These are the original kinetic coefficient sums. They are not
physical fermion-parity sectors. The comparison is bounded after
the original gauge integration, despite the companion actual-Wilson
example showing infinite pointwise essential supremum.

Finally the new interval still has
\[
\sup_{m\text{ in }(3)}\frac{|m|}{g_N^2}
=\frac{(\log N)^{3/4}}{1000K_0N}\longrightarrow0.
\tag{19}
\]
It remains outside the negative mass window required by the
inherited necessary visibility estimate for a polynomially visible
separated physical channel. This theorem therefore establishes an
actual normalized larger-domain bound, but not actual critical-mass
inclusion, the physical Ward residual or the compatible interacting
trajectory. It does not complete the remaining original B08 leaf,
does not change the score, and assumes no physical mass gap.

