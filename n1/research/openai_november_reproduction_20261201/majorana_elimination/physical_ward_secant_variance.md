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
