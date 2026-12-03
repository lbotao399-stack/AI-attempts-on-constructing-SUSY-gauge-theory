# Four Ward readings and a sharp sign bound at the physical clock

Wilson–Majorana B08.3.3, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107). Input `2f3784984322185b635cab23240774c2bdbfcef9`. Li Botao, human operator. Calculation by OpenAI Codex.

## Uniform negative margin from the mass and mixing columns

Fix the vacuum-normalized mass readings $c_1,c_2$ and mixing readings $\tau_1,\tau_2$ of the [three-reading calculation](three_readings_negative_ward_signal.md), at $N-2t>1$ with $p_\pm=(c_2\pm c_1)/2>0$. The two physical Ward identities determine the supercurrent readings from the measured centered slopes $\partial p_\pm$. Set $v=p_-/p_+$ and use the source function $f(v)=(v^{-1/(N-2t)}-v^{1/(N-2t)})/2$. The signed partition is $Z_m$, the numerator is $P$, and the denominator is $\widehat\delta=Z_m^2(c_1\tau_2-c_2\tau_1)$.

Over all positive electric–magnetic midpoint measures with these four readings, the least upper bound is
$$
 \sup\frac{P}{Z_m^2}=
 \begin{cases}
 f(v)(c_1\tau_2-c_2\tau_1),& \tau_2\le-|\tau_1|,\\
 +\infty,& \tau_2>-|\tau_1|.
 \end{cases}
$$
In particular a strictly negative upper bound exists precisely when
$$
 \tau_2\le-|\tau_1|,
 \qquad c_1(c_1\tau_2-c_2\tau_1)<0 .
$$
This tests the four full gauge-integrated readings without a preselected ratio. The [October shooting theorem](../../october_recovery_20261125/14_coupled_shooting.md) still requires a sign on the actual lower face.

Indeed put $X=-\partial p_+/p_+-f(v)$ and $Y=vf(v)-\partial p_-/p_+$. The projected moment theorem linked above gives $X,Y\ge0$ and realizes each $X,Y>0$ with the prescribed two mixing readings. In the two-atom perturbations used there, choose distinct nonzero energies from the two tails to fit the mixing column. The determinant identity gives
$$
 \frac{P}{Z_m^2}=f(v)(c_1\tau_2-c_2\tau_1)
 -p_+\big[(\tau_1-\tau_2)X-(\tau_1+\tau_2)Y\big].
$$
If both coefficients inside the bracket are nonnegative, send $X,Y$ to zero. A negative coefficient allows the corresponding variable to increase without bound with the other held fixed. Finally $f(v)$ has the sign of $1-v=c_1/p_+$.

Equality at a finite upper bound for $\tau\ne0$ requires a single full-source energy, since a nonconstant energy distribution gives $X,Y>0$. At that energy $\sinh E=f(v)$. An electric–full mixed coefficient $d$ then gives $\tau_1=-d f(v)c_1$, $\tau_2=-d f(v)c_2$. Conversely for $f(v)\ne0$ and $c_1\tau_2=c_2\tau_1$, take $d=-\tau_2/(f(v)c_2)$ in the positive matrix construction of the linked calculation. If $c_1=0$ and $\tau\ne0$, the only possible single energy is zero and both mixing slopes vanish there. Thus for $c_1=0$, $\tau_2\le-|\tau_1|$, $\tau\ne0$, every projected measure has $P<0$ while their supremum is zero.

## All eight complete period-36 histories

Use the [archived intervals](rhmc_ward_continued_fields.md) at $N=36$, $t=12$, $m=-1/2592$, $\beta=4\log 36$. Each field contributes all 36 source origins and its Wilson-weighted fundamental lifts. Give chains 0 through 7 the respective probabilities
$$
 (39897,39897,39897,39897,47148,39897,713470,39897)/10^6.
$$
Widen each of the six normalized mean coordinates by $4/10^9$ in either direction. For $r=39/40$ the [rational replay](check_ward_thermal_weight_floor.py) yields
$$
\begin{array}{c|r}
10^{12}(c_1-r c_2)&[1,15879]\\
10^{12}(\tau_1-r\tau_2)&[2597,18437]\\
-10^{12}(\tau_1+\tau_2)&[1371923,1387963]\\
10^{18}P/Z_m^2&[-76469,-50422]\\
10^{18}\widehat\delta/Z_m^2&[-72673,-8677].
\end{array}
$$
Every point of this box has a positive midpoint moment representation for the six projected readings. At each of the 64 corners, set $x=(p_+/p_-)^{1/12}$. Exact rational bisection brackets $x$ and verifies
$$
 \partial p_-/p_- < (x-1/x)/2 < -\partial p_+/p_+ .
$$
The two inequalities are exactly $Y>0$, $X>0$. The projected moment theorem gives a representation of each corner. Positive matrix measures and their six projected readings are closed under convex mixing.

Give each chain other than 6 probability $1/32$ and give chain 6 probability $25/32$. Its entire six-coordinate box of the same width also has a positive midpoint representation. The two enclosed determinants, in the same units, are $[235581,256480]$ and $[811436,863323]$. Interpolate linearly between any point of this latter box and any point of the negative box above, with interpolation parameter $h$ running from 0 to 1. The quadratic numerator has Bernstein coefficients, in units $10^{-18}Z_m^2$,
$$
 [235581,256480],\quad[117062,140535],\quad[-76469,-50422].
$$
Their strict order makes the derivative negative for every $h$. At $h=7942/10000$ the lower bound for $10^{18}P/Z_m^2$ is 12, and at $h=8644/10000$ its upper bound is $-14$. On this smaller interval the three denominator coefficients have lower bounds $142063,106888,70724$. Hence the unique numerator zero satisfies
$$
 7942/10000<h<8644/10000,\qquad
 10^{18}\widehat\delta/Z_m^2\ge70724 .
$$
Here $h$ changes the field probabilities at fixed bare mass.

## A necessary upper bound on the least field probability

For any trial $x>0$, concavity of $y f(y)$ gives the upper tangent at $y=x^{-12}$. Its slope is $(x-1/x)/2-(x+1/x)/24$. Applying the negative-spin slope bound gives the linear inequality
$$
 -\partial p_- +x^{-12}\frac{x+1/x}{24}\,p_+
 +\left(\frac{x-1/x}{2}-\frac{x+1/x}{24}\right)p_-\ge0 .
$$
For any linear test on the six readings, divide it by the sum of the absolute values of its six coefficients. To require it throughout a coordinate box of half-width $4/10^9$, subtract $4/10^9$ from that normalized test at the center. Apply this rule separately to $c_1-(39/40)c_2$ and to the tangent at $x=183/125$. Multiply them by 101111 and 1000000, respectively, then add. Any mixture passing all three sign tests and the thermal inequalities throughout its box must have nonnegative result.

Let $s_i$ be the outward upper value of this combination on chain $i$. If all eight field probabilities are at least $b$, their weighted mean of $s_i$ is bounded above by
$$
 b\sum_{\substack{0\le i\le 7\\\mathrm{saved\ chains}}}s_i
 +(1-8b)\max_i s_i.
$$
The replay uses the rational upper endpoint of each test on each field. It finds $\max_i s_i>0$, a negative sum of the eight $s_i$, and
$$
 \frac{\max_i s_i}{8\max_i s_i-\sum_{\substack{0\le i\le7\\\mathrm{saved\ chains}}}s_i}
 <\frac{39903}{10^6}.
$$
Together with the exhibited mixture this brackets the supremum of the least probability between $39897/10^6$ and $39903/10^6$. With zero added coordinate width, the single tangent at $x=741/500$ alone gives $b<40521/10^6$ for any thermal-compatible mixture. In particular equal probabilities $1/8$ on the eight fields fail a necessary Wilson transfer inequality.

Run `python3 -B check_rhmc_ward_continued_fields.py` from this directory to replay the raw receipts, weights, corners and bounds. The signed unrestricted gauge means entering the lower face of B08.3.3 at the prescribed coupling remain open.
