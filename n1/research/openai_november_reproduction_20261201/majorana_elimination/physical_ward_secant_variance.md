# A positive squared-error test for the physical Ward mass at time $N/3$

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107). Input [6827945f](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/6827945f). Use the original signed thermal transfer and the two independent histories of the [physical secant identity (3)–(4)][secant]. The positive comparison here is on the actual electric and magnetic transition matrices. The test follows the November [reflected-source comparison][su5] with the full Majorana source and the [same-vacuum mass calibration][qcd].

At $t=N/3$ put $h=N/2-t=t/2$. Let $E_i$ be the signed transfer energy in the positive-spin midpoint convention, $s_i=\sinh E_i$, and $H_i$ the positive two-by-two midpoint Gram matrix of the electric and magnetic marks. Its diagonalizing transfer basis may include degeneracies. Represent the full and electric columns of this Gram by vectors $u_i,e_i$, so $A_i=\|u_i\|^2$ and $A_i d_i=\operatorname{Re}\langle u_i,e_i\rangle$. Omit $A_i=0$ in pair probabilities. For $E_i>E_j$ the physical Wronskian $W=c_1\partial c_1-c_2\partial c_2>0$ is the sum of weights
$$
 4 A_i A_j (s_i-s_j)\sinh[h(E_i-E_j)] .
$$
After division by $W$ these give [one exact physical probability][secant]. The denominator and numerator secants, respectively, are
$$
 \frac{s_i d_i-s_jd_j}{s_i-s_j},\qquad
 \frac{s_i s_j(d_i-d_j)}{s_i-s_j}.
$$
Grouping exactly equal energies by summing their midpoint Grams conditions the secants on the two energy values. This preserves their means and can only decrease their second moments. The bounds apply with either resolution. Their means are $\widehat\delta/(Z_N^2 W)$ and $P/(Z_N^2 W)$, with $Z_N$ the true signed partition. The second moments below require no lower bound on a nonzero energy spacing or on an individual $A_i$.

## Removing the divided differences

For a proposed real mass $m_*$ and real slope $\ell$, set
$$
 \rho_i=s_i d_i-\ell(s_i-m_*),\qquad
 R_i=\|s_i e_i-\ell(s_i-m_*)u_i\|^2 .
$$
Thus $A_i\rho_i^2\le R_i$. The deviations of the denominator secant from $\ell$, of the numerator secant from $\ell m_*$, and of the numerator minus $m_*$ times the denominator secant from zero are all
$$
 \frac{b(s_j)\rho_i-b(s_i)\rho_j}{s_i-s_j},
 \qquad b(s)=1,\ s,\ s-m_*,
 \tag{1}
$$
respectively. These differences also allow any common replacement $\rho_i\mapsto\rho_i-c b(s_i)$. Its Gram bound replaces the vector in $R_i$ by that vector minus $c b(s_i)u_i$.

On multiplying the square in (1) by the pair probability only one signed-energy divisor remains. Since $2h=t$ is an integer,
$$
 \frac{\sinh[h(E_i-E_j)]}{s_i-s_j}
 =
 \frac{1}{2\cosh[(E_i+E_j)/2]}
 \sum_{k=0}^{t-1} \exp[(h-k-1/2)(E_i-E_j)] .
 \tag{2}
$$
At equal energies this kernel takes the continuous value $h/\cosh E_i$. The probability gives those pairs zero weight. Formula (2) holds on odd and even thermal tori. It follows by factoring the hyperbolic sine difference in the denominator and using the finite geometric series.

Define $R(q)=\sum_{i\;\mathrm{transitions}} e^{qE_i}R_i$ and $B(q)=\sum_{i\;\mathrm{transitions}}e^{qE_i}A_i b(s_i)^2$. Include source-zero transitions if desired in the nonnegative upper bound for $R$. Let $\Delta_b^2$ denote the physical second moment of (1). Apply $(x-y)^2\le2x^2+2y^2$, extend the resulting positive sum to all ordered pairs, and use (2) with $\cosh[(E_i+E_j)/2]\ge1$. The exponential at $h-k-1/2$ is bounded by the arithmetic mean of the exponentials at the two adjacent integers relative to $h$. Hence
$$
 \Delta_b^2\le\frac4W
  \sum_{k=0}^{t} w_k R(h-k)B(k-h)
 \le \frac{2t}{W}\,[R(h)B(-h)+R(-h)B(h)] .                         \tag{3}
$$
Here the clock weights are $w_0=w_t=1/2$ and $w_k=1$ otherwise. The second inequality follows by convexity of $R(q)B(-q)$, a sum of exponentials with positive coefficients. The endpoints correspond to native separations $t$ and $N-t$; the latter exchanges the temporal spin. Every polynomial in $s_i$ in these squared Grams has degree at most two. The factors $s_i$ and $s_i^2$ give the centered shifts on that orientation, so all endpoint products in (3) can be obtained from the two original spin planes at $t,t\pm1,t\pm2$, including all mixed entries. At $N\ge36$ the required cuts are separated. The positive sums converge by their neighboring thermal traces. The bound holds on the entire bare mass cap.

The mean error also has an exact factorization. With $C(q)=\sum_{i\;\mathrm{transitions}} e^{qE_i}A_i\rho_i$ and $L(q)=\sum_{i\;\mathrm{transitions}} e^{qE_i}A_i b(s_i)$, multiplying (1) by its weights and exchanging $i,j$ in the second term gives
$$
 \mathbb E_W[(1)]=\frac{2}{W}[C(h)L(-h)-C(-h)L(h)] .                 \tag{4}
$$
In particular $|C(q)|^2\le R(q)\sum_{i\;\mathrm{transitions}}e^{qE_i}A_i$. The shift by $c b(s_i)$ cancels exactly in (4). Optimizing the nonnegative quadratic bound in (3) over $c$ can therefore be done separately for each of the three tests.

For example, at $m=-1/2592$ a proposed $\ell m_*<0$ with $\Delta_s<|\ell m_*|$ gives the strict lower-side margin
$$
 P\le -Z_N^2 W\,(|\ell m_*|-\Delta_s).
$$
If $\Delta_1<|\ell|$, the mass is regular and
$$
 \left|P/\widehat\delta-m_*\right|
       \le\frac{\Delta_{s-m_*}}{|\ell|-\Delta_1}.
$$
Thus positive Gram upper bounds on the right of (3) at the same mass can certify both the sign and the physical residual. Their required sizes at the fixed negative endpoint remain to be proved.

## Sampling the original pair law

Put $A(q)=\sum_{i\;\mathrm{transitions}} e^{qE_i} A_i$. Take an ordered pair of independent full-spin spectral draws from the mixture with tilt pairs $(h+1,-h)$ and $(h,-h-1)$ and respective mixing weights proportional to $A(h+1)A(-h)$ and $A(h)A(-h-1)$. Let $L$ be their sum. For $E_i>E_j$ set $v=E_i-E_j$ and accept with probability $(1-e^{-v})(1-e^{-2hv})$. Otherwise reject. Indeed
$$
 (e^{E_i}+e^{-E_j})e^{hv}(1-e^{-v})(1-e^{-2hv})
       =4(s_i-s_j)\sinh(hv).
$$
The accepted pair has exactly the physical Wronskian law and acceptance probability $W/L$. This construction uses the actual tilted spectral measures and their mixing weights. On the running strip $L/W\le N^C\exp[64(t-R)/R]$ by the lower bound below. At fixed positive endpoint $m=1/2592$ the [spin slope limits][positive] give $L/[A(h)A(-h)]\to2e^M$ and $W/[A(h)A(-h)]\to4\sinh M$. Thus the acceptance tends to $1-e^{-2M}=5185/2593^2$. Computational access to those exact spectral measures is a separate requirement.

## Second moments and restriction to bands

For $\ell=m_*=0$ the first two tests bound the actual second moments of the two secants. On the [all-period running mass strip](physical_clock_signed_low_overlap.md), the signed physical endpoint Grams at the five clocks are at most polynomial in $N$, and $W\ge c g^4 R^{-17}\exp[-64(t-R)/R]$, with $R$ the auxiliary even lag of that result. Hence both second moments are at most $N^C\exp[64(t-R)/R]$. Their upper exponential rates per $N$ are at most zero. For bounded trial parameters the same estimate holds for the three residual moments.

At the fixed positive endpoint let $M=\log(2593/2592)$ and choose $0<a<M$. Keep only pairs with one energy in $[M-a,M+a]$ and the other in $[-M-a,-M+a]$. For either secant, or any fixed trial residual (1), the physical second moment **on the omitted pairs** satisfies
$$
 \limsup_{N\to\infty}\frac1N\log
   \mathbb E_W\!\left[|(1)|^2\mathbf1_{\rm omitted}\right]\le-a/6 .
 \tag{5}
$$
Indeed the proof of (3) works after keeping the symmetric set of omitted pairs, including its convexity argument before factorization. At each endpoint orientation at least one transition is outside that spin's forward band. Bound the oriented endpoint sum by the two products in which one factor is restricted to its outside band. The [positive endpoint trace theorem][positive] bounds each uncut diagonal at any of the five neighboring clocks at rate $-M/3$. Its band-tail proof gives at most $-M/3-a/6$ for the outside diagonal. A bounded fixed shift multiplies the integrand by an exponential in $E_i$ and is covered by the same separated-cut tail argument. The $R_i$ and $b(s_i)^2 A_i$ factors are bounded by sums of these diagonals and shifts, including the electric and full spinors. The physical Wronskian has rate $-2M/3$ by [the centered-spin theorem][secant]. This proves (5). Dropping the omission gives upper rate zero for each whole second moment at this endpoint. Individual electric fractions and individual secants can still be unbounded.

[Exact finite replay](check_physical_ward_secant_variance.py). Distinct OpenAI Codex AI reviewer `transfer_review` checked the residual identities, integer-clock trapezoid and endpoint bound, and contributed the mean factorization and band-tail estimate.

[secant]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md
[positive]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_frequency.md
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/Aria/Legion.lean
[qcd]: https://github.com/yang-mills-group/QCD/blob/9b2971888b9d525431bdb398ae2cb3ac33bf28e5/docs/mass-current-normalization.md

## Signed and absolute secants at growing separations

Take the original strict subpole strip and the clock range of [the signed denominator estimates (9)–(11)](subpole_clover_norms_and_ward_clock.md#a-longer-interval-with-positive-signed-ward-denominator). Use the same physical midpoint weights as above, now at $t=R$ and $h=N/2-R$. The pair probability and the rejection identity apply for every such $h>0$. For all sufficiently large $N,R$, with $R\le c\beta^{3/56}$ for sufficiently small fixed $c$,
$$
 \mathbb E_W\left[
 \left|\frac{s_i d_i-s_jd_j}{s_i-s_j}-\frac12\right|
 +R\left|\frac{s_i s_j(d_i-d_j)}{s_i-s_j}\right|\right]
 \le C\left(R^{-2}+R^2\beta^{-3/28}\right).                               \tag{6}
$$
Indeed $A_i|d_i-1/2|\le\|u_i\|\|2e_i-u_i\|/2$. Multiply the first absolute value by the pair weight. The divisor cancels exactly. What remains is at most $2 A_i A_j e^{h(E_i-E_j)}(|s_i(d_i-1/2)|+|s_j(d_j-1/2)|)$. For the second absolute value the corresponding bound has $|s_i s_j|(|d_i-1/2|+|d_j-1/2|)$ in parentheses. Extend both nonnegative bounds to all ordered pairs. They factor into separate positive- and negative-spin single-transition averages. At either orientation the total full weight is at most $Cg^2R^{-4}$. Inserting $|s_i|$ costs a factor $C/R$ by splitting the energy at zero and using the two lags $R\pm\lfloor R/3\rfloor$. With $|s_i(d_i-1/2)|$ the total is at most $Cg^2R^{-5}(R^{-2}+R^2\beta^{-3/28})$ by the same two norms used in (10). The denominator of the pair probability is $W=-2(p_+\partial p_-+p_-\partial p_+)\ge c' g^4 R^{-9}$ by the chord bounds. These estimates prove (6).

On $R\to\infty$, $R^2\beta^{-3/28}\to0$, draw two transitions independently with weights $A_i e^{hE_i}/p_+(R)$ and $A_j e^{-hE_j}/p_-(R)$. For the scaled energies $x=RE_i$ and $y=-RE_j$, each Laplace transform at $z$ near zero is $p_\sigma((1+z)R)/p_\sigma(R)\to(1+z)^{-4}$. Real lags use the positive exponential interpolation of the same transfer spectrum. Between adjacent integers the upper chord and the extrapolated chord from the preceding two integers squeeze the interpolated value to the same scaled limit. The limit law of each draw therefore has density $x^3 e^{-x}/6$ on $x>0$. The transforms on both sides of zero give uniform exponential tails for the scaled energies.

Relative to these independent draws, the pair weight for $E_i>E_j$ is proportional to
$$
 (s_i-s_j)(1-e^{-2h(E_i-E_j)}).
$$
After multiplication by $R$ its integral tends to the mean of $x+y$, which is 8. To pass to the limit, first restrict both scaled energies to a compact subset of the positive quadrant, where $h/R\to\infty$. The uniform exponential moments bound the contribution of the tails, since $R|\sinh(x/R)|\le |x| e^{|x|/R}$. The limiting laws give the axes zero mass. Thus the limiting ordered pair has the product of the two preceding densities times $(x+y)/8$. Also $R W/[p_+(R)p_-(R)]\to16$ and $L/[p_+(R)p_-(R)]\to2$, giving $R W/L\to8$ for the exact rejection sampler.

A signed cancellation is visible when $R^4\beta^{-3/28}\to0$. Weight each single-transition probability additionally by $R^2(d_i-1/2)$. Its Laplace transform tends to $(1+z)^{-6}/4$, since the transform is $R^2(G_{\sigma,EE}-G_{\sigma,BB})((1+z)R)/(2p_\sigma(R))$. The total variations, including a fixed small exponential tilt of either sign, are uniformly bounded by Cauchy–Schwarz and the scaled $E-B$ diagonal in the proof of (11). Tightness and uniqueness of the Laplace transform therefore identify the limiting signed measure as $x^2/80$ times the full single-transition law. Both temporal spins have this same limit.

Test the numerator secant times $R^3$ against any continuous function supported on a compact subset of $x,y>0$. Multiplication by the pair weight cancels the energy divisor. The preceding signed single-transition limits apply to each of the two resulting products. Relative to the limiting pair probability the resulting signed density is
$$
 -\frac{xy}{x+y}\frac{x^2-y^2}{80}=-\frac{xy(x-y)}{80}.
$$
Continuous tests bounded by one and supported inside the positive quadrant approximate the sign of this density there. Hence its integral in absolute value is a lower bound on the limiting inferior of the absolute moment. Under the limiting pair probability, $x+y$ and $x/(x+y)$ are independent with gamma shape 9 at unit rate and beta parameters $(4,4)$ respectively, by changing variables in the two displayed densities. Their relevant moments are $9\cdot10\cdot11=990$ and
$$
 280\int_0^{1/2}[v(1-v)]^4(1-2v)\,dv=\frac7{128}.
$$
Together with (9) and (11) this gives
$$
 R^3\mathbb E_W\frac{s_i s_j(d_i-d_j)}{s_i-s_j}\to0,\qquad
 \liminf R^3\mathbb E_W\left|\frac{s_i s_j(d_i-d_j)}{s_i-s_j}\right|
 \ge\frac{990\cdot7}{80\cdot128}=\frac{693}{1024}.                        \tag{7}
$$
More precisely, the signed numerator secant restricted to $E_i+E_j>0$, multiplied by $R^3$, has mean tending to $-693/2048$. On $E_i+E_j<0$ its mean tends to $+693/2048$. To pass from compact continuous tests to these sectors in the preceding calculation, the exponential bounds dominate the tails of both independent factors after the energy divisor cancels. The total variation of the signed single-transition factor on $x\le0$ vanishes by Cauchy–Schwarz, since the full limiting law gives this set zero mass and the scaled difference-row square has bounded total mass. The same argument removes a shrinking neighborhood of the axes. On a fixed compact set in the positive quadrant, the absolute mass of the strip $|x-y|\le d$ tends uniformly to zero as $d\downarrow0$. In each product integrate first in its unmarked coordinate: its distribution functions converge uniformly to the continuous gamma distribution function, while the marked coordinate has bounded total variation. The tests $x>y$ and $x<y$ are thus admissible separately. Symmetry of the limiting pair probability assigns half the computed absolute integral to each sector with opposite signs. Each positive and negative magnitude part of the original secant consequently has scaled limiting inferior at least $693/2048$. For the denominator secant, its mean minus $1/2$ is exactly
$$
 -\frac{p_+\partial(G_{-,EE}-G_{-,BB})+p_-\partial(G_{+,EE}-G_{+,BB})}{W}.
$$
The numerator here times $R^{11}/(4g^2)^2$, with the displayed minus sign, tends to $24 b_0^2$ by (11)'s two-plane limits. The similarly divided $R^9W$ tends to $64b_0^2$. Thus the mean minus $1/2$, multiplied by $R^2$, tends to $3/8$. The sign cancellation in (7) concerns the actual transfer transitions on this growing clock. The negative endpoint numerator at $N/3$ remains open.

OpenAI Codex derived (6). Internal OpenAI Codex reviewer `transfer_review` checked its two orientations and supplied the limiting pair law, the denominator correction and (7).

## Removing high energies at the prescribed separation $N/3$

Keep the same bare-mass strip. Restore $t=N/3$, $h=N/2-t$ in the exact pair probability. For any integer scale $R\to\infty$ with $R=o(\beta^{3/56})$ and any fixed $\kappa>0$, omit pairs satisfying $|E_i|+|E_j|>\kappa/R$. The probability and both **uncentered second moments on the omitted pairs** obey
$$
 \limsup_{N\to\infty}\frac{R}{t}\log\mathbb E_W\left[
 \left(1+\left|\frac{s_id_i-s_jd_j}{s_i-s_j}\right|^2
          +\left|\frac{s_is_j(d_i-d_j)}{s_i-s_j}\right|^2\right)
 \mathbf1_{\{|E_i|+|E_j|>\kappa/R\}}\right]\le-\kappa .                 \tag{8}
$$
The bound is uniform on the strip. There is also a fixed $c>0$ for which $R=2\lfloor c\beta^{3/56}/2\rfloor$ gives an upper rate $-(\kappa-2)$ for every $\kappa>2$.

For fixed $a>0$, each full spin at lag $R$ assigns at least $c_a g^2R^{-4}$ to forward energies in $[a/(2R),a/R]$. This follows from the positive mass of $[a/2,a]$ in the single-spin density $x^3e^{-x}/6$ above. Propagate both bands to lag $t$ retaining at least the factor $e^{-2a(t-R)/R}$ in their product. In midpoint labeling, one forward band has positive energy and the other negative energy. Relative to their two propagated weights the exact pair multiplier is
$$
 2(s_i-s_j)(1-e^{-2h(E_i-E_j)})\ge c_a/R .
$$
Consequently
$$
 W(t)\ge c'_a g^4 R^{-9} e^{-2a(t-R)/R}.                                  \tag{9}
$$
For the fixed-multiple statement choose $a=1$. If arbitrarily small fixed $c$ failed to retain half the limiting positive band fraction on arbitrarily large periods, choose $c\downarrow0$ and one such period for each $c$ with $R\to\infty$. That sequence satisfies $R^2\beta^{-3/28}\to0$ and contradicts the spin limit. The lower bound for $p_\sigma(R)$ follows from the full-row estimate in the proof of [the clover bound (10)](subpole_clover_norms_and_ward_clock.md#a-longer-interval-with-positive-signed-ward-denominator).

For each secant use (1)–(3) with $\ell=m_*=0$, first with $b(s)=1$, then with $b(s)=s$. Keep the symmetric omission indicator throughout. The positive double sum with tilt $e^{q(E_i-E_j)}$ stays convex in $q$, so its trapezoid is bounded by the two endpoint sums times $t$. At each endpoint, split each energy by its sign. From a fixed disjoint lag $l_0$ or its reflection $N-l_0$, each of the two weights propagates at least $t-l_0$ steps in the direction of its decay. The factors $s^2$ cost at most two steps per leg, using $|\sinh E|^2\le e^{2|E|}$. What remains is bounded by products of disjoint-cut full and electric norms, polynomial in $N$ on the strip. On the omitted set the weight therefore gains $e^{-(t-l_0-2)\kappa/R}$. The probability itself has the same bound before division by $W$, since $s_i-s_j\le e^{|E_i|}+e^{|E_j|}$. Division by (9) costs at most $2a$ in the scaled logarithm. All polynomial factors have zero scaled logarithm since $R\log N/t\to0$. Taking $a\downarrow0$ on the same little-o sequence proves (8). At fixed $c$ take $a=1$.

In particular Cauchy–Schwarz applied to the omitted probability and its second moment gives the same upper exponential rate for the absolute omitted first moment of either secant. Thus on $-b/\beta\le m\le0$ both signed normalized means at $N/3$ reduce to the retained low-energy pairs with a controlled error. Their retained values remain open. The fixed endpoint $m=-1/2592$ lies outside this strip once $\beta>2592b$.

OpenAI Codex derived the physical-clock bound. Internal OpenAI Codex reviewer `transfer_review` checked the two endpoint estimates and contributed the arbitrary-$a$ limit in (8).

### The centered difference and the transfer generator at $N/3$

Differentiate the same positive transfer interpolation at $t=N/3$. The derivative then inserts $-E_i$ in place of the centered multiplier $-\sinh E_i$ with the same source and signed vacuum. For $E_i>E_j$ put $\rho=(E_i-E_j)/(s_i-s_j)$. Write $W_{\rm gen}$ for the Wronskian computed with this derivative. The original pair formula gives $W_{\rm gen}/W=\mathbb E_W\rho$. Globally $0<\rho\le1$. On $|E_i|+|E_j|\le u$,
$$
 1\le\frac{s_i-s_j}{E_i-E_j}
    =\int_0^1\cosh[(1-v)E_j+vE_i]\,dv\le\frac{\sinh u}{u}.
$$
The integral is convex in the two energies, so it is bounded by its maximum at the four vertices of the diamond. There it equals $\sinh u/u$. In (8) take $u=\kappa/R$. On each little-o sequence in that theorem, $\limsup R^2(1-W_{\rm gen}/W)\le\kappa^2/6$ for every $\kappa>0$. This gives $1-W_{\rm gen}/W=o(R^{-2})$. At the fixed multiple allowed there, any $\kappa>2$ gives $1-W_{\rm gen}/W=O(\beta^{-3/28})$. The total variation distance of the two pair probabilities is at most $(1-\mathbb E_W\rho)/\mathbb E_W\rho$, by integrating $|\rho-\mathbb E_W\rho|/(2\mathbb E_W\rho)$.

Write $X,Y$ for the denominator and numerator secants in (6), respectively. In the original $W$ units the infinitesimal-derivative pair contributions are exactly
$$
 \rho X-\frac{k(s_i)-k(s_j)}{s_i-s_j}Y,\qquad k(s_i)k(s_j)Y,
 \qquad k(s)=\frac{\operatorname{arsinh}s}{s},\quad k(0)=1 .
$$
Indeed $s_i d_i=s_i X-Y$ and $s_j d_j=s_j X-Y$. The sign of every numerator pair survives this substitution. On the retained diamond, $u/\sinh u\le k(s_i)k(s_j)\le1$ since $\log(\sinh z/z)$ on $z\ge0$ is convex, equals zero at zero, and therefore is superadditive. Also
$$
 k(s)=\int_0^1(1+v^2s^2)^{-1/2}\,dv,\qquad
 |k'(s)|\le\min\{ |s|/3,1/(3\sqrt3)\}.
$$
Integration along the segment between $s_i$ and $s_j$ bounds the divided difference of $k$ by $(|s_i|+|s_j|)/6\le\sinh(u)/6$ on the diamond, and by $1/(3\sqrt3)$ globally.

For either the positive or the negative magnitude part of the numerator, its decrease in original $W$ units is at most $(1-u/\sinh u)$ times that same original part, plus the omitted absolute first moment from (8). For each magnitude part of the denominator the absolute change is at most
$$
 (1-u/\sinh u)\mathbb E_W|X|+\tfrac16\sinh(u)\mathbb E_W|Y|
 +\mathbb E_W[(|X|+|Y|)\mathbf1_{\rm omitted}].
$$
These estimates compare both physical products to derivatives of the same transfer interpolation. A sign determination for the integrated quotient still requires control of the retained signed terms.

At the growing clock $t=R$ of (6), the leading generator correction itself is fixed. The reciprocal divided difference expands as $1-(E_i^2+E_iE_j+E_j^2)/6$ with a remainder bounded by $C(|E_i|+|E_j|)^4$ in a fixed neighborhood of zero. The scaled pair energies have uniformly bounded exponential moments in a neighborhood of zero by the independent-draw representation above and $RW/[p_+(R)p_-(R)]\to16$. Thus the scaled quadratic term determines the limit. Under the limiting pair density, the mean of $x^2+y^2$ is 50 and the mean of $xy$ is 20. Since $E_j=-y/R$ this gives
$$
 R^2(1-W_{\rm gen}/W)\to(50-20)/6=5
 \qquad (t=R\to\infty,\ R^2\beta^{-3/28}\to0).
$$

OpenAI Codex derived the generator comparison. Internal OpenAI Codex reviewer `transfer_review` supplied the sharp diamond factor and the identity for the generator denominator.

At the growing separation $t=R$, suppose $R^4\beta^{-3/28}\to0$. Write $P_{\rm gen}/\widehat\delta_{\rm gen}$ for the Ward mass with the transfer derivative in each differentiated row. Both masses use the same signed partition. Then they are regular for all sufficiently large periods and
$$
 R^5\left(\frac{P_{\rm gen}}{\widehat\delta_{\rm gen}}
                    -\frac{P}{\widehat\delta}\right)\longrightarrow0.       \tag{10}
$$
Indeed $R^2(k(s_i)k(s_j)-1)$ converges to $-(x^2+y^2)/6$ on compact sets in the scaled energies $x=RE_i$, $y=-RE_j$. Globally its modulus is at most $(x^2+y^2)/6$. The one-variable inequality $1-z/\sinh z\le z^2/6$ follows for $z\ge0$ by comparing the power series of $\sinh z-z$ and $z^2\sinh z/6$, and then by evenness. After cancellation of the secant divisor, the two products in the proof of (7) give uniformly bounded exponentially weighted total variation of $R^3Y$ in $(x,y)$: each term contains one full-spin measure and one signed electric defect measure, both bounded there after a small tilt. The same argument at the axes as in (7) therefore allows the quadratic multiplier. Its limit is symmetric in $x,y$. The limiting signed density $-xy(x-y)/80$ is antisymmetric against the symmetric pair law. Consequently $R^5\mathbb E_W[(k(s_i)k(s_j)-1)Y]\to0$. This cancellation is needed at fifth order.

In the original $W$ units the two denominator means differ by $O(R^{-2})$. For their difference use $X=1/2+(X-1/2)$, $1-\mathbb E_W\rho=O(R^{-2})$, the global bound on $k'$ and (6), which gives $\mathbb E_W|X-1/2|=O(R^{-2})$ and $\mathbb E_W|Y|=O(R^{-3})$. Both means tend to $1/2$. Since $\mathbb E_W Y=o(R^{-3})$ by (7), the error from dividing by the two different means is $o(R^{-5})$. This proves (10). Under the stronger [clock condition (4)](subpole_clover_norms_and_ward_clock.md), $R^{61}[\log(2+R)]^3=o(\beta^{3/2})$, the same signed calibration now gives
$$
 R^4\left(P_{\rm gen}/\widehat\delta_{\rm gen}-m\right)\longrightarrow 21/2 .
$$

For the denominator itself the first difference in its own Wronskian units has a nonzero coefficient:
$$
 R^4\left(\frac{\widehat\delta_{\rm gen}}{Z_N^2W_{\rm gen}}
               -\frac{\widehat\delta}{Z_N^2W}\right)
 \longrightarrow-\frac{13}{8}.
$$
Write $L=x^2-xy+y^2$ in this calculation only. The signed measure $R^2(X-1/2)$ against the pair probability has limiting density $(x^3+y^3)/(80(x+y))=L/80$ relative to the limiting pair law: the positive and negative spin defects enter with coefficients $x/(x+y)$ and $y/(x+y)$. Canceling the secant divisor as in (7) gives polynomially weighted convergence here as well. Set $\tau=(k(s_i)-k(s_j))/(s_i-s_j)$. The exact difference of the two normalized readings is
$$
 \frac{\operatorname{Cov}_W(\rho,X)-\mathbb E_W(\tau Y)}{\mathbb E_W\rho}.
$$
The expansion $R^2(\rho-1)\to-L/6$ and $R\tau\to-(x-y)/6$ holds on compact sets. The first multiplier is bounded in modulus by $C(x^2+y^2)$ globally, using its expansion at zero and $0<\rho\le1$ elsewhere. For the second, the bounds on $k'$ give $R|\tau|\le C(|x|+|y|)$ by splitting at $|E_i|+|E_j|=1$. Thus the weighted convergence just proved applies to both products.

The limiting pair law is the equal mixture of independent gamma laws with shapes $(5,4)$ and $(4,5)$ at unit rate, by expanding its factor $(x+y)/8$. Its expectations satisfy $\mathbb E L=30$, $\mathbb E(x^4+y^4)=2520$, $\mathbb E(x^3y+xy^3)=1440$, and $\mathbb E(x^2y^2)=600$. It follows that $\operatorname{Var}(L)=2520-2(1440)+3(600)-30^2=540$ and $\mathbb E[xy(x-y)^2]=1440-2(600)=240$. The coefficient is $-(540+240)/480=-13/8$.

### Moving the physical measurement time

Return to $t=N/3$, $h=N/2-t$ and the fixed multiple $R=2\lfloor c\beta^{3/56}/2\rfloor$ in (8). For complex $z$, continue the transfer interpolation from $t$ to $t+Rz$. For the positive gap $v=E_i-E_j$, the exact factor multiplying the original pair weight is
$$
 K_z(v)=\frac{\sinh[(h-Rz)v]}{\sinh(hv)},\qquad
 \frac{W(t+Rz)}{W(t)}=\mathbb E_W K_z(v).                               \tag{11}
$$
Every fixed compact set of $z$ lies inside the two disjoint cuts for all sufficiently large $N$, in the sense that its real separations do. The exponential bounds at the two cuts dominate the transfer sum on compact subsets of this strip and give holomorphy there. For $R|z|\le h$ one has
$$
 \left|K_z(v)e^{Rzv}-1\right|
 =\frac{|e^{2Rzv}-1|}{e^{2hv}-1}
 \le\frac{e^{2R|z|v}-1}{e^{2hv}-1}\le\frac{R|z|}{h}.
$$
The last inequality is convexity of the exponential on $[0,2hv]$.

In (8) one may multiply the omitted integrand by $e^{AR(|E_i|+|E_j|)}$ for any fixed $A>0$. In its proof the two-leg bound gains $e^{-(t-l_0-2-AR)\kappa/R}$ and (9) is unchanged. Hence the scaled upper rate is still $-(\kappa-2)$ for $\kappa>2$. Every sequence of periods and strip masses has a subsequence on which $Rv$ has a limiting probability $\mu$ supported on $[0,2]$. Along any such subsequence, truncation at $\kappa>2$ followed by (11) gives locally uniformly in complex $z$
$$
 \frac{W(t+Rz)}{W(t)}\longrightarrow\int_{[0,2]}e^{-z x}\,d\mu(x).
                                                                    \tag{12}
$$
Uniformity on compact sets follows by the uniform derivative bound for $e^{-zx}$ on $0\le x\le\kappa$ and the tilted tail estimate. The real part of the limit after multiplication by $e^{i\operatorname{Im}z}$ is at least $e^{-2|\operatorname{Re}z|}\cos(|\operatorname{Im}z|)$ for $|\operatorname{Im}z|<\pi/2$. Thus on every compact subset of this strip $W(t+Rz)$ has no zero at sufficiently large cutoff, uniformly in the bare-mass strip. On the smaller scales $R\to\infty$, $R=o(\beta^{3/56})$, the bound works for every $\kappa>0$ with rate $-\kappa$. Then $\mu$ is concentrated at zero and the ratio in (12) converges to one locally uniformly. By differentiating at zero this gives $0\le\liminf[-RW'(t)/W(t)]\le\limsup[-RW'(t)/W(t)]\le2$ at the fixed multiple and limit zero on the smaller scales. Here the prime differentiates the separation.

For real $z$ the two signed secants admit a test for a nearby zero. Take $F=X$, $Y$, or $Y-m_*X$ with bounded real $m_*$. The unnormalized contribution in the original $W(t)$ units is $\mathbb E_W[K_z F]$ at the shifted clock. Suppose it vanishes. For $\kappa>2$ and $|z|\le A$ one has
$$
 |\mathbb E_W F|\le \tanh(\kappa |z|/2)\,\mathbb E_W|F|
                          +\varepsilon_N,\qquad
 \limsup_{N\to\infty}\frac R t\log\varepsilon_N\le-(\kappa-2).           \tag{13}
$$
To see this, on $0\le v\le\kappa/R$ take the largest and smallest values of $K_z(v)$, extending it at zero by $1-Rz/h$. The logarithmic derivative in $v$ is $(h-Rz)\coth[(h-Rz)v]-h\coth(hv)$. The function $w\mapsto w\coth(wv)$ on $w>0$ has derivative strictly between zero and one: at $y=wv>0$ these two inequalities reduce to $\sinh(2y)>2y$ and $1-e^{-2y}<2y$. Consequently the ratio of the maximum to the minimum is at most $e^{\kappa |z|}$. Divide $K_z$ by the arithmetic mean of those extrema. On the retained set the result differs from one by at most $\tanh(\kappa |z|/2)$. The extrema are bounded above and away from zero uniformly on this real window. On the complement use the tilted tail estimate for $1+|X|^2+|Y|^2$ and (11). Taking the expectation against $F$ proves (13).

In particular if $\mathbb E_W|F|>0$, $(R/t)\log\mathbb E_W|F|\to0$, and a sequence of zeros has $z\to z_0$, (13) gives $\limsup|\mathbb E_W F|/\mathbb E_W|F|\le\tanh|z_0|$ by taking $\kappa\downarrow2$. On the smaller scales the same bound with every $\kappa>0$ forces that fraction to tend to zero. The zero-free conclusion of (12) concerns the positive Wronskian. Applying (13) to the physical signed denominator or numerator requires its actual signed margin at the reference clock.

Input for (10)–(13): [62e5d665](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/62e5d6651bca93a5d799ef9e477462b6969a3e16). OpenAI Codex derived these implications. Internal OpenAI Codex reviewer `transfer_review` checked the signed fifth-order cancellation, the complex thermal image and the sharp real-clock inequality. The [finite replay](check_physical_ward_secant_variance.py) uses rational midpoint weights; [the Lean proof](WardMomentExtrema.lean) checks the algebra of the two signed parts in (13).

### A three-clock sign test at the fixed negative endpoint

On the whole bare cap let $j$ be a disjoint separation before the midpoint, $h=N/2-j$, and $d$ an integer displacement. Assume $j+d$ and $j+2d$ are separated from the source supports and $0<|d|<h$. The exact likelihood of a pair at $j+d$ relative to its law at $j$ is its unnormalized factor $K=\sinh[(h-d)v]/\sinh(hv)$ divided by $\mathbb E_j K=W(j+d)/W(j)$, with $v=E_i-E_j$ as in (11) (here the subscript on $\mathbb E_j$ denotes the separation). Its squared relative variation, the chi-squared divergence $\chi^2=\mathbb E_j[(K/\mathbb E_j K-1)^2]$, uses only one additional second moment. The thermal reflection gives exactly
$$
 K^2=\frac{\sinh[(h-2d)v]}{\sinh(hv)}
             +\left(\frac{\sinh(dv)}{\sinh(hv)}\right)^2.                 \tag{14}
$$
The expectation of the first term is $W(j+2d)/W(j)$, including its sign after reflection if $j+2d>N/2$. The second term lies between zero and $(d/h)^2$ by monotonicity of $\sinh x/x$ on $x\ge0$. For the sharper two-sided enclosure put $M=W(N/2-|d|)/W(j)$, the expectation of $|\sinh(dv)|/\sinh(hv)$. Its square is a lower bound on the mean second term, and $M|d|/h$ is an upper bound. At odd $N$ this optional reading uses the half-integer transfer interpolation.

If $j+2d<N/2$, a relative bound uses only three ordinary clock readings. The last term in (14) divided by $K^2$ is bounded by $d^2/(h-d)^2$. Writing $B=W(j)W(j+2d)/W(j+d)^2$ therefore gives
$$
 \max(0,B-1)\ \le\ \chi^2\
       \le\ \frac{B}{1-d^2/(h-d)^2}-1 .                                  \tag{15}
$$
For $F=X$, $Y$, or $Y-m_* X$, its value on a fixed pair is independent of the clock. Cauchy–Schwarz after subtracting $\mathbb E_j F$ gives
$$
 \left|\mathbb E_{j+d}F-\mathbb E_jF\right|^2
 \le \operatorname{Var}_j(F)\,\chi^2.
$$
All the prerequisites of (15) hold for $t=N/3$, $N\ge36$, $3\mid N$, using either $j=t-1,d=1$ or $j=t+1,d=-1$. At $m=-1/2592$ a sufficient test for the actual physical $P(t)<0$ is that either neighboring mean $\mathbb E_jY$ is negative and
$$
 (\mathbb E_jY)^2>
 \operatorname{Var}_j(Y)
 \left(\frac{W(t-1)W(t+1)}{(1-36/N^2)W(t)^2}-1\right).                  \tag{16}
$$
The same three Wronskians serve both neighbors. Each uses the physical full source and original signed vacuum. To upper bound the variance one can use (3) at $j$ with $b(s)=s$ and $\ell=m_*=0$, subtracting $(\mathbb E_jY)^2$. The geometric sum there uses $2h=N-2j$ terms and the separated cuts $j,N-j$ with their two neighboring shifts. This gives a finite-cutoff test using integrated Gram readings. Establishing (16) for the signed Wilson–Majorana law on the running trajectory remains open.

The same data enclose the regular target mass. For any value $m_*$ equal to $P(t)/\widehat\delta(t)$ the mean of $Y-m_*X$ at $t$ vanishes. By (15),
$$
 (\mathbb E_jY-m_*\mathbb E_jX)^2\le
 \left(\frac{B}{1-36/N^2}-1\right)
 \left(\operatorname{Var}_jY-2m_*\operatorname{Cov}_j(X,Y)
                           +m_*^2\operatorname{Var}_jX\right).
$$
If $(\mathbb E_jX)^2>[B/(1-36/N^2)-1]\operatorname{Var}_jX$, the same bound for $X$ guarantees regularity at $t$. The quadratic inequality then has positive leading coefficient after moving its right side to the left. Its two real roots enclose the mass, with coinciding roots allowed. Intersecting the intervals from $j=t-1$ and $j=t+1$ preserves the target. In these bounds each variance can be replaced by the variance of the conditional mean given $v$, since the reweighting depends only on $v$ and preserves the conditional mark law.

On the strict subpole strip the same change of probability also sharpens (13) for collections of signed tests with small total magnitude. At $j=t$, $d/R\to z$ real and bounded, (11) and the tilted tail bound show that along a subsequence with limiting probability $\mu$ in (12),
$$
 1+\chi^2\longrightarrow
 \frac{\int_{[0,2]}e^{-2zx}\,d\mu(x)}
      {(\int_{[0,2]}e^{-zx}\,d\mu(x))^2}\le\cosh^2 z.                   \tag{17}
$$
Indeed for $a\le e^{-zx}\le b$ on $[0,2]$, the nonnegative product $(e^{-zx}-a)(b-e^{-zx})$ gives $\mathbb E e^{-2zx}\le(a+b)\mathbb E e^{-zx}-ab$. Dividing by the squared mean and completing the square gives $(a+b)^2/(4ab)=\cosh^2 z$ with $a,b$ the two endpoint extrema. On $R=o(\beta^{3/56})$ the limiting probability is at zero and $\chi^2\to0$. Thus a zero at the shifted clock implies $\limsup|\mathbb E_t F|/\sqrt{\operatorname{Var}_t(F)}\le\sinh|z|$ wherever the variance is positive, and limit zero on the smaller scales. This follows for varying tests, even if their magnitude tends to zero exponentially. At zero variance a constant test has identical means at the two clocks.

OpenAI Codex derived (14), the covariance bound, and (17) from the same pair law. Internal OpenAI Codex reviewer `transfer_review` checked the reflected clock sign and contributed the relative form (15). The finite replay checks both reflected terms, the variance bound and its sign conclusion on rational transfer data.

[Reconstruction from several neighboring clocks](ward_clock_interpolation.md) gives the finite absolute interpolation error at both endpoints and an exponential rate on the original strict subpole strip.
