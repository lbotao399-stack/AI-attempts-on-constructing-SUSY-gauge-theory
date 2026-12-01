# The finite Hessian grid for the October pole supplier

**Signed independent source audit — OpenAI Codex.** Sources below are relative to `submissions/openai-20261028/submission` at `b379615f559643d30b49fb2e05e1efb83d755fc8`.

Let $n=m.\mathrm{val}$ be the torus side and let $i=(\mathrm{coord}\,1,b)$ select the transverse link and color $b$. For $j\in\mathbb Z/n\mathbb Z$ write $k_j=je_0$ for the external site momentum along axis zero. The source's `Awards F P` gives exactly
$$
 A_j=\frac{\mathrm{beat}\,P\,0\,2\,[\mathrm{relay}(-k_j)i,\mathrm{relay}(k_j)i]}
 {\mathrm{cents}(m)}
 =\mathrm{shop}\,m\,[F_{ii}(\mathrm{mon}\,k_j)],
 \qquad \mathrm{cents}(m)=n^4 .
$$
Here the second derivative is the complex multilinear extension of the real Hessian; the character directions at generic $j$ are complex. The second leg supplies the external momentum. The outer factor cancels the Hessian volume; the internal normalized four-dimensional grid average in `shop` still remains. The Laurent wave is $e^{+ik\cdot v}$ and $\mathrm{mon}\,k_j=(2\pi j/n)e_0$ modulo $2\pi$. [`Loops/Fourier.lean:18,23,430`](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Loops/Fourier.lean#L430) · [`CellFourier/Mesh.lean:18`](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/CellFourier/Mesh.lean#L18)

Write the restricted symbol as
$$
 F_{ii}(t e_0,k)=
 \sum_{\substack{\ell\in\mathbb Z,\ v\in\mathbb Z^4\\\mathrm{external\ and\ internal\ Fourier\ modes}}}
 c_{\ell,v} e^{i\ell t+ik\cdot v}.
$$
Restricting the three other external coordinates to zero *sums* their Laurent coefficients. It does not retain just their zero modes. For $q\in\mathbb Z/n\mathbb Z$ let $r_n(q)$ be any shortest signed integer representative. Orthogonality twice gives
$$
 \widehat A_q=\frac1n\sum_{\substack{j\in\mathbb Z/n\mathbb Z\\\mathrm{external\ grid}}}
 A_j e^{-2\pi i jq/n}
 =\sum_{\substack{\ell\equiv q\!\pmod n,\ v\in n\mathbb Z^4\\\mathrm{Fourier\ modes}}}c_{\ell,v}.
$$
In contrast `stock` retains exactly $v=0$. The positive analytic strip in `Firm` permits twice differentiating its series. By `polar_clock` and the definition of `keelRay` the continuum-symbol coefficient is
$$
 \alpha=\mathrm{alphaPay}\ b\ (\mathrm{profitable}\ F)
 =\tfrac12\operatorname{Re}\left.\frac{d^2}{dt^2}
        \mathrm{stock}(F_{ii}(t e_0,\cdot))\right|_{t=0}
 =-\tfrac12\operatorname{Re}\sum_{\substack{\ell\in\mathbb Z\\\mathrm{external\ modes}}}\ell^2 c_{\ell,0}.
$$
The source already includes the factor $1/2$ in `profitable`, and `alphaPay` multiplies the quadratic Taylor coefficient of that symbol by two. [`Loops/Fourier.lean:453`](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Loops/Fourier.lean#L453) · [`MomentumIntegral.lean:136–161`](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/MomentumIntegral.lean#L136)

The finite estimator is $-\tfrac12\operatorname{Re}\sum_{q\in\mathbb Z/n\mathbb Z} r_n(q)^2\widehat A_q$, summing external residues. Its two errors in absolute value are bounded by
$$
 \tfrac12\sum_{\substack{|\ell|>n/2\\\mathrm{external\ modes}}}\ell^2|c_{\ell,0}|
 +\tfrac12\sum_{\substack{\ell\in\mathbb Z,\,v\in n\mathbb Z^4\setminus\{0\}\\\mathrm{external\ and\ internal\ modes}}}\ell^2 |c_{\ell,v}|.
$$
Indeed $r_n([\ell])^2\le\ell^2$ and they coincide for $|\ell|\le n/2$, including the even Nyquist tie. If $\mathrm{Firm}\,\sigma\,K$ holds on the joint strip, take $0<\tau<\tau'<\sigma$. Shifting all five Fourier contours to imaginary parts $-\tau'\operatorname{sgn}(\ell)$ and $-\tau'\operatorname{sgn}(v_i)$ gives $|c_{\ell,v}|\le K e^{-\tau'(|\ell|+|v|_1)}$. Thus for the finite number $B=\sum_{\ell,v}e^{\tau(|\ell|+|v|_1)}|c_{\ell,v}|$ the displayed error is at most
$$
 \frac{8B}{e^2\tau^2} e^{-\tau n/4}
 +\frac{2B}{e^2\tau^2} e^{-\tau n}.
$$
One finite grid cannot determine the unwrapped derivative under `Awards` alone: $F_{ii}(te_0,k)=1-\cos(nt)$, extended by the same periodic formula in the zeroth external coordinate and zero in other channel pairs, obeys the same side-$n$ awards as $P=0$ while $\alpha=n^2/2$. For the actual supplier the coefficient is recovered in the common-symbol limit over increasing sides.

**Actual supplier.** The real `PoleTest p R μ` is `fineMag (input G n x) p R μ`, equal to $\tfrac12\log\det(\mathrm{rankAux})-\log\det(\mathrm{grenade})$ in the submitted definitions. Under the supplier hypotheses `gemF` provides its exact `Awards (amena μ G T)`. In `FullPlanned.pouring`, line 30 fixes $y=\mathrm{inch}\,L$ and the common symbol $G'=\mathrm{amena}\ y\ G\ X$ for that choice of input sequence, line 40 obtains the awards on *every* selected side $m_i$, and lines 46–51 supply the common strip, the finite recording and the shell remainder for `alphaPay b (profitable G')`. Thus the estimator tends to that same coefficient as $m_i.\mathrm{val}\to\infty$ at fixed supplier inputs. A varying shell or strip requires a uniform error estimate before jointly passing to its limit. [`Spectral/AuxReferences.lean:46,138`](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Spectral/AuxReferences.lean#L46) · [`OneLoop/Lattice.lean:356`](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Lattice.lean#L356) · [`FullPlanned.lean:30–51`](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/FullPlanned.lean#L30)

## Sharpened analytic remainder

**Signed independent coefficient check — OpenAI Codex.** For the restricted symbol on the open five-variable product strip of common width $\sigma>0$ and cap $K$, put $z=e^{-\sigma}$. The contour estimate at every $0<\sigma'<\sigma$ and passage to the limit for each individual coefficient give $|c_{\ell,v}|\le K z^{|\ell|+|v|_1}$ without a boundary analyticity assumption. For every real $x\ge0$,
$$
 x^2-\operatorname{dist}(x,n\mathbb Z)^2
 =2n\sum_{\substack{j\ge0\\\mathrm{folding\ boundaries}}}
       (x-(j+1/2)n)_+ .
$$
Both sides vanish on $[0,n/2]$, remain continuous, and acquire slope $2n$ more at every folding boundary. At $x=|\ell|$ the left-hand side is exactly $\ell^2-r_n([\ell])^2$. Write $f=n/2-\lfloor n/2\rfloor$. Summing the preceding identity over the two signs of $\ell$ cancels the estimator's factor $1/2$. For $h=(j+1/2)n$, the positive integer tail is
$$
 \sum_{\substack{u>h\\\mathrm{positive\ integer\ frequencies}}}(u-h)z^u
 =z^{jn+\lfloor n/2\rfloor+1}
   \left(\frac{1-f}{1-z}+\frac{z}{(1-z)^2}\right).
$$
Thus the external absolute error is bounded by $K E_n(z)$, where
$$
 E_n(z)=\frac{2n z^{\lfloor n/2\rfloor+1}}{1-z^n}
     \left(\frac{1-f}{1-z}+\frac{z}{(1-z)^2}\right).
$$
The internal absolute error is bounded by
$$
 K\frac{z(1+z)}{(1-z)^3}
 \left[\left(\frac{1+z^n}{1-z^n}\right)^4-1\right].
$$
Indeed the bracket is the sum of $z^{|v|_1}$ over the nonzero $v\in n\mathbb Z^4$. The preceding prefactor divided by $K$ is half the sum of $\ell^2 z^{|\ell|}$ over the integers. Keeping the wrapped weight $r_n([\ell])^2$ in the internal bound reduces that prefactor to $K[z(1+z)/(1-z)^3-E_n(z)]$. All the estimates hold for each positive integer $n$; the decay as $n$ grows presupposes common $K,\sigma$.

For even $n=2m$, the scalar symbol
$$
 \frac{\cos((m-1)t)-\cos((m+1)t)}{2\cosh((m+1)\sigma)}
$$
has cap at most one on the strip by $|\cos(a(x+iy))|\le\cosh(a y)$ for nonnegative integer $a$. Its samples vanish by the equality $m+1\equiv-(m-1)\pmod n$. Half its second derivative at zero equals $n/[2\cosh((m+1)\sigma)]$. For odd $n=2m+1$, replacing $m-1$ in the numerator by $m$ gives the same zero-sample property and coefficient $n/[4\cosh((m+1)\sigma)]$. Both examples are independent of the internal momentum. For fixed $\sigma$, their positives and negatives give indistinguishable sample pairs with coefficient separation twice those values. This proves the scale $n e^{-\sigma n/2}$ is necessary for recovery uniformly over the capped scalar-symbol class. These examples make no assertion of realizability by the specific finite Wilson determinant.

## Block-side parity and ordered slope

**Signed scope check — OpenAI Codex.** With the hypotheses of `common_hessian_supplier` fixed as quantified there, the remainder bound $D$ is independent of block side $L$, determinant data and period sequence. At each $L$ it supplies a single symbol and a common positive strip and cap along the given sequence of periods $m(j).\mathrm{val}\to\infty$. Thus its coefficient $\alpha_L$ and the finite estimator $\widehat\alpha_{L,j}$ above obey, for $L.\mathrm{val}>1$ and every sufficiently large $j$ in that sequence,
$$
 \left|\frac{\widehat\alpha_{L,j}}{\log L.\mathrm{val}}+G.\mathrm{slopeConstant}\right|
 \le\frac{|\widehat\alpha_{L,j}-\alpha_L|+
     |\alpha_L+G.\mathrm{slopeConstant}\log L.\mathrm{val}|}{\log L.\mathrm{val}}
 \le\frac{1+D}{\log L.\mathrm{val}}.
$$
Consequently one may choose a diagonal $j(L)$ on either parity of admissible block sides tending to infinity. The threshold depends on the supplied strip and cap. The estimate at $L.\mathrm{val}=1$ is unnormalized. October's original `HorizCalc` and its RG caller retain `Odd L.val`, and the recursive forest uses `Tree.select _ M.odd_side`.

For the source's $SU(2)$ matrices $A,B,C$, `trace_color` gives the physical metric $-\operatorname{Re}\operatorname{tr}(XY)/2$. These three matrices are orthonormal and span. The brackets $[A,B]=2C$, $[B,C]=2A$, $[C,A]=2B$ give $\operatorname{ad}_A^2=\operatorname{diag}(0,-4,-4)$ in that frame, with cyclic permutations for $B,C$. The sum of the three adjoint traces is invariant under orthogonal frame changes by bilinearity. Hence $G.\mathrm{casimir}=-(-8-8-8)/3=8$, and the signed limit is $-11\cdot8/(24\pi^2)=-11/(3\pi^2)$. [Color metric and adjoint trace](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/Colors.lean#L71) · [Concrete brackets](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Examples/SU2.lean#L49) · [Odd-side RG input](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Level/Transition.lean#L153)

## Two determinant-Hessian samples

**Signed independent check — OpenAI Codex.** Fix one transverse diagonal channel $i=(\mathrm{coord}\,1,b)$ of the common supplier. Let $n=m.\mathrm{val}\ge1$ be an admitted period, $h=2\pi/n$, and $e_0$ the external momentum axis. For the supplied symbol $F$, let $B_n(t)=\mathrm{shop}\,m\,[F_{ii}(te_0,\cdot)]$ and $f(t)=\mathrm{stock}\,[F_{ii}(te_0,\cdot)]$. These are the normalized internal grid average and the normalized internal torus integral. The joint periodic symbol is holomorphic and bounded by $K$ on the product strip of width $\sigma>0$. The target coefficient is $\alpha=\operatorname{Re}f''(0)/2$.

For each complex $t$ with $|\operatorname{Im}t|<\sigma$, shift the four internal Fourier contours by signed heights $r<\sigma$ and let $r\uparrow\sigma$. The internal mode of index $v\in\mathbb Z^4$ has modulus at most $K e^{-\sigma |v|_1}$, where $|v|_1$ is the sum of the four absolute coordinates. Grid averaging retains exactly the indices in $n\mathbb Z^4$, whereas torus integration retains zero. Therefore throughout the external strip
$$
 |B_n(t)-f(t)|\le K
 \sum_{\substack{v\in n\mathbb Z^4\setminus\{0\}\\\mathrm{internal\ Fourier\ modes}}}e^{-\sigma|v|_1}
 =K\left[\left(\frac{1+e^{-\sigma n}}{1-e^{-\sigma n}}\right)^4-1\right].
$$
Both averages are holomorphic in $t$ by uniform domination on compact subdisks. Cauchy's derivative estimate on interior circles followed by $r\uparrow\sigma$ bounds $|(B_n-f)''(0)|/2$ by the last expression divided by $\sigma^2$. Since $|B_n(t)|\le K$, the same estimate gives $|B_n^{(4)}(x)|\le 24K/\sigma^4$ at every real $x$. Taylor's integral remainder at $h$ and $-h$ consequently yields
$$
 \left|\frac{B_n(h)-2B_n(0)+B_n(-h)}{2h^2}-\frac{B_n''(0)}2\right|
 \le\frac1{12h^2}\int_0^h (h-u)^3
 (|B_n^{(4)}(u)|+|B_n^{(4)}(-u)|)\,du
 \le\frac{K h^2}{\sigma^4}.
$$

For the actual real determinant $P=\mathrm{PoleTest}\,p\,R\,(\mathrm{inch}\,L)$, `rank_positive` and `pole_peaks` give analyticity at zero under the supplier hypotheses. The lemma `note_perm` makes the complexified second Taylor coefficient symmetric; `beat_as_cost` multiplies it by $2!$ to obtain the Hessian. In `Awards`, exchanging its two opposite Fourier legs therefore proves $B_n(h)=B_n(-h)$ exactly. With the finite normalized samples $A_0=B_n(0)$ and $A_1=B_n(h)$, this gives
$$
 \left|\frac{\operatorname{Re}(A_1-A_0)}{h^2}-\alpha\right|
 \le\frac{K h^2}{\sigma^4}
  +\frac{K}{\sigma^2}\left[\left(\frac{1+e^{-\sigma n}}
                                 {1-e^{-\sigma n}}\right)^4-1\right].
$$
The bound includes $n=1$, where $A_1=A_0$. For $n=2$ the positive and negative external residues already coincide.

The $n^{-2}$ rate is necessary over the even capped scalar symbols for this pair of observations. For $n\ge2$ take the two internal-momentum-independent symbols
$$
 \pm\frac{K(1-\cos t)(\cos h-\cos t)}{(1+\cosh\sigma)^2}.
$$
Both have strip cap $K$ and vanish at $0,h,-h$. Their half second derivatives at zero are the two opposite numbers of magnitude $K\sin^2(\pi/n)/(1+\cosh\sigma)^2$. Thus every estimator of the half second derivative from those two samples has worst-case error at least this magnitude, which is at least $4K/[n^2(1+\cosh\sigma)^2]$ by concavity of sine on $[0,\pi/2]$. The lower bound uses the stated scalar class; realization by the Wilson determinant would require a separate argument.

Pinned source at `b379615f559643d30b49fb2e05e1efb83d755fc8`, relative to `submissions/openai-20261028/submission/YM/Next/STATIONARY`. [pole_peaks](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Spectral/AuxReferences.lean#L172) · [use with rank_positive](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Loops/HessianMatch.lean#L729) · [note_perm](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Infrastructure/Jets.lean#L352) · [beat_as_cost](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Shape/GaugeJets.lean#L107) · [Awards](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Loops/Fourier.lean#L430)
