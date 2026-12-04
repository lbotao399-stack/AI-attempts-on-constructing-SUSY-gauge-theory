# Sharp sign test from four physical Ward readings

Wilson–Majorana B08.3.3, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107), input `06f651e8`. The November QCD definition `Transported` carries the marked density on its vacuum history. The November chiral lemma `paid` divides the integrable marked reading by that history's nonzero partition. Here the Wilson transfer formula supplies a common positive matrix measure for the original electric current and the full electric-plus-magnetic current. Their products in the Ward determinant use two independent histories normalized by the same signed vacuum $Z_m$. [QCD source][qcd] · [Chiral source][chiral] · [Wilson transfer calculation][ward]

At the original clock $t=N/3$, put $k=(N-2t)/2>1$. Use the earlier separated clock $t-1$. In the basis of the full source $w$ and electric source $e$, let $dL$ be the forward matrix measure there and $x=e^{-2E}$ at signed transition energy $E$. The first two readings are $W=\int dL_{ww}>0$ and $H_{EE}=\int dL_{ee}>0$. The remaining two are the original mixing readings $\tau_1,\tau_2$. With $b=-(\tau_1+\tau_2)>0$ and $a=\tau_1-\tau_2$, the centered derivative identities at $t$ give
$$
 b=\int(1-x)\,dL_{ew},\qquad a=\int x^k(1-x)\,dL_{ew},\qquad
 \frac{2P}{bZ_m^2}=\int (x^k-c)(1-x)\,dL_{ww},\qquad c=\frac ab .
$$
Indeed the forward weight at $t$ is $\sqrt{x}\,dL$, its reverse partner is $x^k$ times this weight, and $\sqrt{x}\sinh E=(1-x)/2$.

## Four-reading threshold

Write $d=b^2/(H_{EE}W)$. For $0<c<1$ and $k\ge2$, let $z$ be the unique number in $(0,1)$ satisfying
$$
 z^{k-1}-c=(k-1)z^{k-2}(1-z)(2-z),\qquad
 \lambda=\frac{c+(1-z)z^{k-1}}{2-z}.
$$
The four readings force a strictly negative **upper bound** on $P/Z_m^2$ over compatible positive transfer measures exactly when
$$
 \boxed{\displaystyle d>1-\frac{c}{\lambda}.}
$$
At equality every finite-energy representation still gives $P<0$, with supremum zero. Below threshold some compatible finite atomic measures give $P>0$. In the range $(1-z)^2\le d\le1$ the sharp value is
$$
 \sup\frac{P}{Z_m^2}=\frac{bW}{2}\big[\lambda(1-d)-c\big].
$$
For $c=1$ the same formula for the supremum holds for $0<d\le1$ with $\lambda=1$. For $d>1$ it remains a strictly negative upper bound. Compatibility here concerns these four normalized readings. The [four-column residual test](ward_two_spin_clock_residual.md) also applies when the two mixing coefficients have opposite signs.

To prove the bounds, Cauchy–Schwarz gives $\int(1-x)^2dL_{ww}\ge dW$. The difference between $(x^k-c)(1-x)+\lambda(1-x)^2$ and $\lambda-c$ is
$$
 x\big[(1-x)x^{k-1}+c-\lambda(2-x)\big].
$$
On $[0,1]$, maximize $[c+(1-x)x^{k-1}]/(2-x)$. The derivative has the sign of $c-x^{k-1}[1-(k-1)(2/x-3+x)]$ in the interior. The square bracket increases strictly from negative values to one, and its product with $x^{k-1}$ increases strictly wherever positive. This proves uniqueness and the stated stationarity equation. For $c<1$ one has $c<\lambda<1$. On $[1,2]$ use $x^{k-1}\ge c$ and $\lambda\ge c$. On $[2,\infty)$ use $x^{k-1}\ge1$ and $\lambda\le1$. Thus the displayed difference is nonpositive everywhere, with equality only at $0,z$ for $c<1$. When $c=1$, the bound follows from $(1-x)(x^{k-1}-1)\le0$.

Weights on $0,z$ attain the scalar bound at every $d$ between $(1-z)^2$ and one. Moreover
$$
 z^k-c=z^{k-2}(1-z)[2(k-1)-kz]>0.
$$
Hence the value at $z$ is positive and $(1-z)^2<1-c/\lambda$. For $d<(1-z)^2$, use just $z$ in the scalar problem. At threshold a measure supported at positive nodes can attain zero only if the full-source measure is supported at $z$, which violates its required second moment. For $c=1$ use $0,1$. The following construction justifies all the supremum statements with finite energies and **both** prescribed mixing readings.

## Dependence on the cutoff

For fixed $0<c<1$ let $y$ be the solution in $(c,1)$ of $y(1+\log y)=c$. It maximizes $(v-c)(-\log v)$ for $c\le v\le1$, with maximum $(y-c)^2/y$. With $k\ge2$ the threshold obeys
$$
 0\le\frac{(y-c)^2}{y}-(k-1)(\lambda-c)
 \le\frac{3(1-c)(\log c)^2}{2(k-1)},\qquad
 \lim_{k\to\infty}(k-1)\left(1-\frac c\lambda\right)
 =\frac{(y-c)^2}{cy}.
$$
Indeed, put $v=x^{k-1}$ in the maximization for $\lambda-c$. Only $v\in[c,1]$ contributes to the maximum. If $s=-\log v/(k-1)$ and $u=1-e^{-s}$, then $0\le s-u\le s^2/2$ and $0\le u-u/(1+u)\le s^2$. The expression being maximized is $(v-c)u/(1+u)$. These pointwise bounds give the asserted error after taking maxima. For integer $k$, a simpler bound is $\lambda-c\le(1-c)/k$: on the unit interval $(1-x)(x^{k-1}-c)\le(1-c)(1-x)x^{k-1}$ and $k(1-x)x^{k-1}\le1-x^k$. The [Lean replay](WardMomentExtrema.lean) checks the last inequality and the extension of a certified unit-interval bound to the complete positive half-line. In particular, at each cutoff the sufficient negative-margin test $d>(y-c)^2/[cy(k-1)+(y-c)^2]$ uses only the four original readings. This inequality can be used with the actual cutoff-dependent $c$ before taking any limit.

## Exact reduction for any real mixing ratio

For finite probabilities on $x>0$, write $h(x)=(x^k-c)(1-x)$ and $v(x)=(1-x)^2$. Then
$$
 \frac{2}{bW}\sup\frac{P}{Z_m^2}
 =\sup_{\int v\,d\nu\ge d}\int h\,d\nu
 =\min_{\ell\ge0}\left[\sup_{x\ge0}\{h(x)+\ell v(x)\}-\ell d\right].
$$
Every physical measure gives the scalar probability $d\nu=dL_{ww}/W$. Conversely take a finite atomic scalar probability with strict slack. Add an atom at $R>1$ of probability $R^{-2-3k/2}$, multiplying the original probabilities by the complementary weight. The change of $\int h\,d\nu$ tends to zero since $h(R)/R^{k+1}\to-1$. Form the Gram matrix of $1-x,x^k(1-x)$ in $W\,d\nu$. Its first diagonal converges to $W\int v\,d\nu$, its mixed entry converges to the old mixed entry, and its last diagonal diverges: the three tail contributions divided by $W$ are $R^{-3k/2}(1-1/R)^2$, $R^{-k/2}(1-1/R)^2$ and $R^{k/2}(1-1/R)^2$.

The least squared norm of a scalar function having inner products $b,a$ with these two functions is
$$
 \frac{b^2}{G_{11}}+
 \frac{(a-bG_{12}/G_{11})^2}{G_{22}-G_{12}^2/G_{11}} .
$$
Take the linear combination given by the inverse Gram matrix. For large $R$ the squared norm is below $H_{EE}$ by strict slack. Multiplying the full-source weights by this function and its square supplies the mixed and electric entries of positive rank-one weights. Add the unused electric norm in the $ee$ entry. This fixes all four inputs exactly. Mix in an arbitrarily small probability at a finite point with $v>d$ to recover boundary optima. A zero node can first be moved to a positive number after giving the constraint strict slack. The argument also applies to arbitrary positive measures with finite required moments for the upper bound.

For duality, the scalar supremum as a function of the lower constraint is finite on the real line, concave by mixing, and nonincreasing. At $d$ choose a supporting slope $-\ell\le0$. Testing the support line on each single atom yields $h(x)+\ell v(x)\le\sup_{\int v\,d\nu\ge d}\int h\,d\nu+\ell d$. The converse inequality follows by integration. Continuity includes $x=0$ in the pointwise test.

## Calibration on the whole mass interval

At $N=36$, for each $|m|\le1/2592$, take the four-origin means on chains $1,4,6$ with weights $8/24,11/24,5/24$. Include the fundamental-lift errors. Widen each of $W,H_{EE},\tau_1,\tau_2$ independently by $10^{-8}$ around its certified mass-cell interval. Across all eight cells and all choices of the four inputs in their boxes,
$$
 -1232974\ \le\ 10^{18}\sup\frac{P}{Z_m^2}\ \le\ -967495 .
$$
The lower endpoint concerns the supremum at each choice of four inputs. Only the upper endpoint bounds every compatible numerator. The replay verifies $c>1/32$, $1/4<d<1$. The maximizing node has $z^5>c$, hence $(1-z)^2<1/4$. To bound $\lambda-c$, it bisects the exchange of signs of
$$
 (\lambda-c)(2-x)-(1-x)(x^5-c)
$$
on $[0,1]$ by exact polynomial root counts. The input intervals include the validated seven-mass interpolation on each field. [Mass interpolation](check_ward_mass_bank.py) · [Rational verification](check_ward_one_clock_sign.py)

Each box is nonempty as a thermal moment problem. At $t-1$ put both diagonal masses equal to $10^{-7}$ on each of the nodes $e^{-E}=8,16$. Put the remaining diagonals and zero mixed entry at node one. At the two tails solve the displayed equations for $a,b$; the bounds on both mixed entries are strictly below $10^{-7}$ at every allowed input. All three matrix weights are positive definite. The [fixed-mass Wilson–Maxwell comparison](ward_one_clock_reference_limit.md) leaves this one-clock sign region at large cutoff. Two displaced full-source norms restore a negative sign in that comparison. Membership of the unrestricted Wilson expectation in the measured boxes and the displaced-clock estimates on its common physical trajectory remain open.

Human operator Li Botao. OpenAI Codex calculation. Separate internal OpenAI Codex mathematical reviews by `scoring` and `transfer_review`.

[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[ward]: ward_electric_short_clock_margin.md
