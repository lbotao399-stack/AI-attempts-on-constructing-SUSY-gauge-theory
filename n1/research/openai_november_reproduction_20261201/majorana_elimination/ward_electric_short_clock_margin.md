# A negative Ward margin from the earlier electric and full-source norms

Wilson–Majorana B08.3.3, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107). Use the [original two-spin transfer measure and centered mixing currents](ward_centered_matrix_slopes.md) on one signed vacuum at the specified mass and coupling. Write $n=N-2t$ at $t=N/3$. Keep only clocks where the separated clover transfer formula applies.

Let $dM$ be the real two-current forward measure at $t$, including its physical normalization. Its electric and full-source vectors are $e=(1,0)^{\mathsf T}$ and $w=(1,1)^{\mathsf T}$. Write $dM_{ew}=e^{\mathsf T}dM w$ and use the same convention for the two diagonal measures. At signed transition energy $E$, set $q=e^{-E}$, $y=q^n$ and $f(y)=(q^{-1}-q)/2$. The reverse measure at $t$ is $y\,dM$. In the notation of the [matrix sign test](ward_centered_matrix_slopes.md#sharp-bound-for-the-original-ward-numerator), put $a=\tau_1-\tau_2$, $b=-(\tau_1+\tau_2)$. The measured derivatives satisfy
$$
 \partial p_+=-\int f\,dM_{ww},\quad
 \partial p_-=\int yf\,dM_{ww},\quad
 b/2=\int f\,dM_{ew},\quad a/2=\int yf\,dM_{ew},\quad
 P/Z_m^2=a\partial p_++b\partial p_- .
$$

Choose an integer $k\ge1$ with $2k\le n$ and separated sampled clocks $t-1,t-3,\ldots,t-2k+1$. For the original three-slice clover insertions $t-2k+1\ge3$ and $N-(t+1)\ge3$ suffice. Let $H_{ww}$ be the larger of the full-source forward readings $p_+$ at the earliest and latest of these clocks. Let $H_{EE}$ be the corresponding maximum of the two forward electric diagonal readings. For $b>0$ these are strictly positive. If the measured quantities satisfy
$$
 2|\tau_1|\sqrt{H_{ww}H_{EE}}\le \eta k b^2,\qquad 0\le\eta<1 ,
$$
then the **original signed Ward numerator** obeys
$$
 \boxed{\displaystyle \frac{P}{Z_m^2}\le
 -(1-\eta)\frac{k b^3}{2H_{EE}}<0 .}
$$
The coefficient $a$ can have either sign. The estimate applies at each cutoff with its measured norms.

## Transfer calculation

The full-source sum of the two negative centered derivatives is
$$
 -\partial p_+-\partial p_-=\int(1-q^n)f(q^n)\,dM_{ww}\ge0 .
$$
Pointwise, including $q=1$ by direct evaluation,
$$
 (1-q^n)f(q^n)
 =2q f(q^n)^2\,\frac{1+q+\cdots+q^{n-1}}{1+q}
 \ \ge\ 2f(q^n)^2\!
 \sum_{\substack{0\le j<k\\\text{odd clock shifts}}} q^{2j+1}.
$$
Pairing the first $2k$ consecutive powers proves this inequality. [Lean replay](WardMomentExtrema.lean)

For each selected odd shift, Cauchy–Schwarz for the positive matrix measure gives
$$
 \begin{aligned}
 (b/2)^2 &\le G_{+,EE}(t-2j-1)\int q^{2j+1} f(q^n)^2\,dM_{ww},\\
 (\partial p_+)^2 &\le p_+(t-2j-1)\int q^{2j+1} f(q^n)^2\,dM_{ww}.
 \end{aligned}
$$
The first factors are the integrals of $q^{-2j-1}$ against $dM_{ee},dM_{ww}$ respectively. Both readings are log-convex in the clock by Hölder's inequality, hence bounded above by their stated endpoint maxima. It follows that
$$
 -\partial p_+-\partial p_-\ge \frac{k b^2}{2H_{EE}},\qquad
 (\partial p_+)^2\le
 \frac{H_{ww}}{2k}(-\partial p_+-\partial p_-).
$$
In $P/Z_m^2=b(\partial p_++\partial p_-)+2\tau_1\partial p_+$, these inequalities bound the magnitude of the last term by $\eta b(-\partial p_+-\partial p_-)$. This proves the result on the original product of the two normalized histories.

For $k=1$, retaining the real electric–full cross reading $G_{+,ew}(t-1)$ gives the following bound for either sign of $a$ whenever $b>0$.
$$
 \frac{P}{Z_m^2}\le
 \frac{\tau_1^2 p_+(t-1)}{2b}
 -\frac{\big[b^2+\tau_1 G_{+,ew}(t-1)\big]^2}{2b\,G_{+,EE}(t-1)} .
$$
Indeed $P/Z_m^2\le-2b\int q f^2\,dM_{ww}-2\tau_1\int f\,dM_{ww}$. Complete the square by adding $\tau_1/(2bq)$ to $f$. The unshifted term is $\tau_1^2 p_+(t-1)/(2b)$. Cauchy–Schwarz on the electric source bounds the squared integral from below because
$$
 \int \left(f+\frac{\tau_1}{2bq}\right)\,dM_{ew}
 =\frac b2+\frac{\tau_1}{2b}G_{+,ew}(t-1).
$$

When $\tau_1=0$ and $b>0$, choose $4k\le n$. Pair also the last $2k$ powers, disjoint from the first. Their terms give $2q^{n-2j-1}f(q^n)^2$. In reverse-spin Cauchy–Schwarz the other factor is the electric norm at $t-2j-1$ because $q^{2n}/q^{n-2j-1}=q^{n+2j+1}$. Since $a=b$, summing both contributions gives
$$
 -\frac{P}{Z_m^2}\ge \frac{b^3}{2}
 \sum_{\substack{0\le j<k\\\text{odd clock shifts}}}
 \left(\frac{1}{G_{+,EE}(t-2j-1)}+
       \frac{1}{G_{-,EE}(t-2j-1)}\right).
$$
This supplies a nonzero magnitude even when the two central spin matrices agree on the full source. Applying it to a candidate mass still requires the original mixing readings and bounds for the separated electric norms.

## Two measured earlier clocks

Retain the individual diagonal norms instead of replacing them by endpoint maxima. The two Cauchy bounds under the sum give
$$
 -\partial p_+-\partial p_-\ge \frac{b^2}{2}
 \sum_{\substack{0\le j<k\\\text{sampled shifts}}}\frac1{G_{+,EE}(t-2j-1)},\qquad
 -\partial p_+-\partial p_-\ge 2(\partial p_+)^2
 \sum_{\substack{0\le j<k\\\text{sampled shifts}}}\frac1{p_+(t-2j-1)} .
$$
The same sign proof uses these reciprocal sums in place of $k/H_{EE}$ and $k/H_{ww}$. At $N=36$, $m=-1/2592$, the [32 four-origin records](ward_earlier_planes36.json.xz) contain $9216$ complex ordered enclosures. At every origin the real and imaginary intervals overlap the prior solve on all three common clocks. Take chains $1,4,6$ with probabilities $8/24,11/24,5/24$ and their Wilson-weighted fundamental lifts. All five forward electric and full diagonals are positive. The endpoint-max criterion fails at every admissible $k=1,2,3,4,5$. At $k=2$, widening each mixing reading and each of the four forward norms at $t-1,t-3$ by $10^{-8}$ gives $\eta\le879/1000$ and $10^{18}P/Z_m^2\le-1356000$ for every compatible thermal law. [Exact replay](check_ward_earlier_planes.py)

These six-coordinate neighborhoods admit finite positive matrix measures. At $t-1$, assign both diagonal weights in the $(w,e)$ basis the value $10^{-7}$ at $q=8,16$. Subtract their contributions from the two diagonal readings at $t-1,t-3$. For each diagonal the ratio of the remaining earlier reading to the remaining later reading lies strictly between $1$ and $9$. Thus positive weights at $q=1,1/3$ fit the two readings, since $q^{-2}=1,9$. Give these two nodes zero mixed weight. At the tail nodes solve the two mixing equations in the [one-clock calculation](ward_one_clock_sharp_sign.md). Each mixed weight has absolute value below the assigned diagonal. This proves simultaneous feasibility of all six inputs.

The complete fixed-field mixture itself gives $-715337\le10^{18}P/Z_m^2\le-714451$ from the ordered reconstruction. Its reverse electric reading at $t-1$ is at most $-196719/10^{12}$ and its reverse full reading is at most $-331490/10^{12}$. The forward full readings at $t-1,t-3,t-5$ also violate log-convexity. The reduced box tests a physical implication even though appending these measured quantities makes it inconsistent. Across the whole mass interval the [sharp four-reading criterion](ward_one_clock_sharp_sign.md) uses only $t-1$.

### All 36 origins

At the same lower bare mass use all 36 origins on each of the three selected fields with their original weights. The 108 records contain 31,104 complex plane intervals. The original four origins per field and the [32 additional origins per field](ward_earlier_planes_full36.json.xz) give the following bounds. At independent width $10^{-8}$ in the two mixing readings and the four forward norms at $t-1,t-3$,
$$
 \eta^2\le\frac{713177}{10^6},\qquad
 \eta\le\frac{84449789}{10^8},\qquad
 10^{18}P/Z_m^2\le-1682953
$$
for every compatible positive thermal measure. The last two bounds use the unrounded rational bound on $\eta^2$. With only the two norms at $t-1$ and the same mixing box the sharp one-clock test gives $10^{18}P/Z_m^2\le-1350823$. For two clocks the four-node construction above still realizes every choice in the six-coordinate box. After the $q=8,16$ subtraction the earlier/later norm ratios lie in $[47254,48701]/10^4$ (electric) and $[42454,42554]/10^4$ (full). The two absolute mixed weights are at most $41749/10^{12}$ and $3/10^{12}$, respectively.

The direct three-field calculation gives
$$
 10^{18}P/Z_m^2\in[-1063359,-1062466],\qquad
 10^{18}\widehat\delta/Z_m^2\in[-406703,-405704].
$$
Its reverse full reading at $t-1$ lies in $[-103680,-103614]/10^{12}$. Its forward combination $10^{18}[p_+(t-3)^2-p_+(t-1)p_+(t-5)]$ lies in $[145150199,145168042]$. Either sign excludes a positive transfer representation of these complete measurements. Application of the reduced-box bound to the unrestricted theory requires its six gauge-integrated readings in the box. [Receipt and rational interval replay](check_ward_earlier_orbits.py)

Internal OpenAI Codex reviewer `scope_review` independently reconstructed the determinants, both signs of the positivity defect, the reciprocal two-clock bound and its feasibility from the raw Slurm receipts. The 5,184 real/imaginary comparisons with the central three clocks and all 648 direct-coordinate comparisons overlapped.

## A case with opposite derivative coefficients

For any $n\ge4$ use the two forward atoms at $q=2,4$ with real current vectors $(-1,2)^{\mathsf T}$ and $(1,0)^{\mathsf T}$. Give the corresponding outer products weights $1$ and $r=2(2^n+1)/(5(4^n+1))$. The full-source projection is one for both vectors. The original mixing currents then give
$$
 b=\frac32-\frac{15r}{4}>0,\qquad
 a=2^n\frac32-4^n\frac{15r}{4}=-b,\qquad
 H_{ww}=H_{EE}=\frac12+\frac r4\quad(k=1).
$$
Since $2^n\ge16$, $r\le1/32$ (multiply through and use $5x^2-64x-59>0$ at $x\ge16$). Hence $b\ge177/128$ and $2H_{EE}/b\le130/177<3/4$. The sign bound applies with $\eta=3/4$, and $\widehat\delta/Z_m^2=b(p_-+p_+)>0$. The centers have rank two. With those centers and mixing readings alone the [sharp supremum](ward_centered_matrix_slopes.md#sharp-bound-for-the-original-ward-numerator) is infinite. One earlier electric norm and one earlier full-source norm already give $P/Z_m^2\le-b^3/(8H_{EE})$ for every compatible thermal law. This is an exact projected measure example.

Human operator Li Botao. OpenAI Codex calculation and separate internal OpenAI Codex mathematical review of the two-spin normalization, clock ranges and inequalities.
