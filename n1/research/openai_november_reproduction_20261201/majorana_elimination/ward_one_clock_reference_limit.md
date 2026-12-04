# What the four Ward readings miss in the free comparison

Wilson–Majorana B08.3.3. Keep the clover marks, antiperiodic fermion and clock $t=N/3$ in the [finite thermal Wilson–Maxwell sum](finite_thermal_negative_ward.md). Fix $m=-d$ with $0<d\le1/2592$, and put $M=-\log(1-d)$. The full-source spin norms are $p_\pm$, the mixed electric–full readings are $Q_\pm$ and $\partial$ is their centered clock difference. Then $b=-2\partial Q_+$ and $a=2\partial Q_-$ in the [four-reading test](ward_one_clock_sharp_sign.md).

## First nonzero reverse-spin electric slope

For each nonzero spatial Fourier mode $j\in\mathbb Z^3$ put $z=2\pi|j|$. In the periodic Maxwell comparison with the constant potential mode omitted,
$$
 \lim_{3\mid N,\ N\to\infty}\frac{N\partial Q_-}{p_+}
 =-\frac{\displaystyle\sum_{\substack{j\ne0\\\text{spatial modes}}}
 z^2(e^{-z/3}-e^{-2z/3})/(1-e^{-z})}
 {\displaystyle 2\left[3+\sum_{\substack{j\ne0\\\text{spatial modes}}}
 z(e^{-z/3}+e^{-2z/3})/(1-e^{-z})\right]} .
$$
For the [compact ordered zero-mode prescription](fixed_period_compact_ward_sign.md), replace the three in the denominator by two. The numerator summands are strictly positive. The two limits multiplied by $10^9$ lie in $[-5211734877,-5211734876]$ and $[-5409164593,-5409164592]$, respectively. [Outward spatial-sum replay](check_ward_one_clock_reference.py)

To see the order and sign, use the electric, magnetic and mixed numerators of [the exact transverse-polarization sum](finite_thermal_critical_mass.md#scaling-the-full-thermal-sum). At momentum $2\pi j/N$ the magnetic numerator multiplied by $N^2$ tends to $2z^2$. The gluino and photon pole energies $E_{\rm f},\omega$ satisfy $E_{\rm f}\to M$, $N\omega\to z$. On the forward gluino arc the mixed term in $Q_-$ is the magnetic numerator times $\pm\sinh\omega/\sinh E_{\rm f}$, with the photon arc sign. The centered difference multiplies it by $-\sinh(E_{\rm f}\pm\omega)$. Cancelling the common photon factor $2\sinh\omega$ gives opposite limits on the short and long arcs, with the short arc negative. The electric diagonal in this spin has the additional wrong-spin factor bounded by $C_d|2\pi j/N|^2$. Its contribution before spatial summation is bounded by $C_d|2\pi j/N|^3$ times the photon weights and forward gluino factor. The reverse gluino arc costs $e^{-M(N-2t)}$, including at zero spatial momentum.

After removal of the common positive pole normalization, spatial average and $e^{-Mt}$, the leading positive-spin diagonal contributes $z(e^{-z/3}+e^{-2z/3})/[(1-d)N(1-e^{-z})]$ per nonzero mode in the limit after multiplication by $N$. The mixed derivative contributes $-z^2(e^{-z/3}-e^{-2z/3})/[2(1-d)N^2(1-e^{-z})]$ at order $N^{-2}$. In the first sum the zero mode supplies $3/(1-d)$, or $2/(1-d)$, after multiplication by $N$. The extra factor of $N$ on the derivative is allowed under the spatial sum: $N^2$ times its forward mixed and wrong-spin factors is bounded by $C_d(|j|^2+|j|^3)$, and the [pole estimate](finite_thermal_negative_ward.md#entire-thermal-sum) supplies a summable exponential in $|j|$. The rescaled reverse contribution tends to zero. This proves the limit at fixed $d$.

## Opposite signs at identical four readings

The preceding limit and $-\partial Q_+/p_+\to\sinh M$ give $b>0$ and $a/b<0$ for all sufficiently large admitted periods. At $s=t-1$ the electric and full forward norms, each divided by $p_+(t)$, tend to $e^M$. Thus
$$
 \lim_{3\mid N,\ N\to\infty}\frac{b^2}{G_{+,EE}(s)p_+(s)}
 =(1-e^{-2M})^2<1.
$$
At each such period choose $0<x<1$ with $(1-x)^2>b^2/[G_{+,EE}(s)p_+(s)]$. The scalar atom there has $(x^{(N-2t)/2}-a/b)(1-x)>0$. The [finite-atom recovery](ward_one_clock_sharp_sign.md#exact-reduction-for-any-real-mixing-ratio) supplies a common positive current measure with precisely the same four readings and $P>0$. The actual free comparator has $P<0$. Thus a deduction from those four readings and transfer positivity alone fails already on the reference negative endpoint.

## A sign test with displaced ordinary norms

For the original signed law use any integer $L\ge2$ for which the three clocks $s-L,s,s+L$ and the centered difference at $t=s+1$ have separated clovers. Suppose $p_\pm(s)>0$, $b>0$ and
$$
 p_+(s-L)\le8p_+(s),\qquad p_-(s+L)\le p_-(s)/2,\qquad
 -\frac{b\,p_-(s)}{6p_+(s)}\le a\le b/2.
$$
The physical two-history determinant satisfies
$$
 \boxed{\displaystyle \frac{P}{Z_m^2}\le
 -\frac{b\,p_-(s)}4(1-2^{-2/L})<0.}
$$
In fact $p_+(s)\le p_+(s-L)^{2/(L+2)}p_+(s+2)^{L/(L+2)}$ by Hölder on the positive transfer measure. Interpolation of $p_-(s+2)$ between $s,s+L$ gives the reverse bound. Thus $u=-\partial p_+\le p_+(s)(1-8^{-2/L})/2$ and $v=\partial p_-\le-p_-(s)(1-2^{-2/L})/2$. If $a\ge0$, use $u\ge v$ in $P/Z_m^2=-au+bv\le(b-a)v$. If $a<0$, use the lower bound on $a$ and $1-8^{-2/L}\le3(1-2^{-2/L})$. Both cases give the displayed margin.

At $m=-1/2592$ take $L=4096$. Integer powers give $4<(2592/2591)^{4096}<8$. For sufficiently large admitted periods the fixed displacement stays within the separated transfer clocks. The pole calculation at each of these fixed offsets from $t$ gives $p_+(s-L)/p_+(s)\to e^{ML}$ and $p_-(s+L)/p_-(s)\to e^{-ML}$. The ratio $p_-(s)/p_+(s)$ has a strictly positive limit and $a/b\to0$. Thus all the displayed hypotheses hold eventually in both reference conventions. For each sufficiently large **fixed** $N$ this certificate also holds in the unrestricted interacting compact Wilson–Majorana theory for every sufficiently small positive $g$. Indeed the [fixed-period compact theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md#1-the-limiting-covariance-of-two-clovers-at-fixed-period) applies to any of these pairs of clovers with their original spin traces. Full–full and electric–electric contact-free marks and the finite centered differences are linear combinations of its two-clover marks. The [normalized compact expansion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b3b30aa366f6eab57bb95daf1226164fc4b7686f/n1/research/stage45_ordered_physical_ward_20261128/fixed_period_compact_ward_log.md) gives convergence of each signed physical reading divided by $g^2$ to its compact coefficient. All the required strict inequalities survive simultaneously on this finite list. The geometric choice $N\ge12300$, $3\mid N$, makes $s-L\ge3$; the asymptotic sign may require a larger period.

Write $b^0_N,p^0_{-,N}(s)$ for the two positive compact coefficients. Shrinking the positive-coupling interval to retain at least half of each leading coefficient gives the actual bound
$$
 \frac{P}{Z_m^2}\le
 -\frac{g^4 b^0_N p^0_{-,N}(s)}{16}(1-2^{-1/2048}) .
$$
On this same interval, $a/b<0$ and $b^2/[G_{+,EE}(s)p_+(s)]<1$. Thus the alternative positive-numerator moment model exists even for the four **actual interacting readings**. The upper end of the proved coupling interval can depend on $N$. Its coverage of a single prescribed $g^2=K/\log N$ and the required finite prefix remain open. At the separate first cutoff $N=36$ the [known fixed-period calculation](fixed_period_compact_ward_sign.md) gives a positive numerator across this mass cap for sufficiently weak coupling.

Human operator Li Botao. OpenAI Codex calculation. Internal OpenAI Codex reviewer `transfer_review` separately derived the spin and normalization factors, enclosed both mode sums, and checked the finite-atom obstruction and displaced-clock test. Internal reviewer `scoring` checked the marked-source hypotheses and the order of limits for the compact interacting corollary.

## A physical displacement and a measured Ward mass below $-31/N$

Take $3\mid N$, $N\ge82944$, $m=-32/N$, $t=N/3$, $s=t-1$ and $L=\lfloor N/32\rfloor$. Thus $m$ is inside the original closed bare-mass interval. The following six readings suffice at this period: $a,b$, the two full norms at $s$, the forward full norm at $s-L$, and the reverse full norm at $s+L$. For the compact ordered coefficient their ratios satisfy the simultaneous outward bounds

| Observable | Enclosure in millionths |
|---|---:|
| $a/b$ | $[-134599,-134448]$ |
| $p_-(s)/p_+(s)$ | $[942803,943665]$ |
| $p_+(s-L)/p_+(s)$ | $[3792139,3797474]$ |
| $p_-(s+L)/p_-(s)$ | $[269929,270319]$ |

In particular $b>0$, $a<0$, $7|a|p_+(s)<bp_-(s)$, $p_-(s)<p_+(s)$, and the last two ratios are strictly below $19/5$ and $271/1000$, respectively. These strict tests on the **original interacting readings** imply
$$
 0<\frac{\widehat\delta}{Z_m^2}\le \frac87 b p_-(s),\qquad
 N\frac{P}{\widehat\delta}<-31 .
$$
Indeed log convexity between $s-L,s,s+2$ gives $-\partial p_+(t)\le p_+(s)[1-(5/19)^{2/L}]/2$. Interpolation between $s,s+L$ gives $\partial p_-(t)\le-p_-(s)[1-(271/1000)^{2/L}]/2$. In the earlier identity $P/Z_m^2=a\partial p_++b\partial p_-$ these imply
$$
 \frac{P}{Z_m^2}\le -\frac{b p_-(s)}{14}
 \left[7\big(1-(271/1000)^{2/L}\big)-\big(1-(5/19)^{2/L}\big)\right].
$$
Thermal reflection gives $p_+(N-s)=p_-(s)<p_+(s)$, so log convexity gives $p_+(t)\le p_+(s)$. Likewise $p_-(t)\le p_-(s)$. The original denominator is $bp_-(t)+|a|p_+(t)$ in vacuum units. Both terms are positive since a nonzero positive transfer measure has strictly positive norms at the intermediate clocks. The upper bound on the denominator now gives the Ward mass bound with coefficient $-N/16$ multiplying the square bracket. To see its magnitude, put $u=\log(1000/271)$ and $v=\log(19/5)$. Since $32L\le N\le33L$, $L\ge2592$, the inequalities $x-x^2/2\le1-e^{-x}\le x$ for $x\ge0$ give
$$
 \frac N{16}\left[7(1-e^{-2u/L})-(1-e^{-2v/L})\right]
 \ge4(7u-v)-\frac{7\cdot33\,u^2}{8L}
 >\frac{31217}{1000}-\frac{154}{3\cdot2592}>31 .
$$

### All inverse periods in one interval computation

Use the electric, magnetic and mixed numerators $E,B,C$ and the two directions $f,g$ of [the finite pole formula (1)](finite_thermal_critical_mass.md#scaling-the-full-thermal-sum). The compact spatial zero mode contributes the electric and magnetic arcs in the ratio $2:1$ with opposite spin projectors, as in [the compact finite sum](fixed_period_compact_ward_sign.md#compact-leading-amplitudes). For comparison of time arguments the replay multiplies **all** $N^4p_\pm$ and $N^5\partial Q_\pm$ by the same $e^{32/3}$ in the source's common units. Thus the reported ratios retain the original clock dependence.

Put $h=1/N$. On each of eight closed subintervals of $[0,1/82944]$, enclose $\sin(\pi j h)/(\pi j h)$ between $1-(\pi jh)^2/6$ and $1$ for each retained spatial index $0\le j\le24$. For either pole energy $E_{\rm pole}$ the source dispersion supplies $2(\cosh E_{\rm pole}-1)/h^2$. With square root $D$, its scaled energy $E_{\rm pole}/h$ lies between $D(1-h^2D^2/24)$ and $D$ by integrating the derivative of $\operatorname{arsinh}$. The zero-mode exponent $\log(1-32h)/h$ lies between $-32-512h-32^3h^2/[3(1-32h)]$ and $-32-512h$ by its convergent series. These bounds extend continuously to $h=0$. Use $0\le 1/32-L/N\le h$ and the exact $s/N=1/3-h$. The retained cube has $49^3-1$ nonzero spatial modes after restoring signs and permutations.

For the omitted shell $l=\max_i|j_i|\ge25$, put $z=2\pi|j|$; then $z<11l$ and its multiplicity is at most $26l^2$. Write $|q|^2=2w$ with the [finite photon variables](finite_thermal_negative_ward.md#pole-and-spatial-zero-mode). The photon energy obeys $N\omega\ge 2N\operatorname{arsinh}(\sin(\pi l/N))\ge4\operatorname{arsinh}(1)l>(7/2)l$ by concavity. For $25\le l<64$, $\sin x\ge x-x^3/6$ and $\operatorname{arsinh}x\ge x-x^3/6$ give $N\omega>6l$ using $N\ge82944$. All arc lengths exceed $3N/10$. The Wilson pole obeys $E_{\rm f}\ge-\log(1-32h)$, so the scaled fermion exponential on either arc is less than $e^{32(1/3-3/10)}<3$.

Here $99/100<A=1-32h+w\le7$, $N|q|\le z$, $\sinh\omega\ge |q|$ and $\sinh\omega\le2|q|$. The Wilson gap identity with $1+m=1-32h$ gives $2A(\cosh E_{\rm f}-1)\ge w$, hence $\sinh\omega/\sinh E_{\rm f}<8$. It follows that $|E|,|B|,|C|$ are at most $8|q|^2,2|q|^2,16|q|^2$, respectively. Since $|x|\le1$, the full and mixed-mark numerators have magnitudes at most $52|q|^2$ and $32|q|^2$. Also $\cosh E_{\rm f}<21$ and
$$
 N\sqrt{2(\cosh E_{\rm f}-1)}
 =\frac{N\sqrt{(A-1)^2+\sum_{i\;\mathrm{spatial\ axes}}\sin^2 k_i}}{\sqrt A}
 \le2(32+3z)
$$
by $w\le2|q|$. Consequently $N|\sinh(fE_{\rm f}+g\omega)|\le 7\cdot8(32+3z)+42z\le256(32+z)$. The remaining inverse pole factor $[4A(1+e^{-NE_{\rm f}})(1-e^{-N\omega})]^{-1}$ is below one. Summing four arc pairs over a shell bounds each scaled norm and each scaled mixed derivative in absolute value by $5\cdot10^8 l^4 e^{-9l/5}$ for $25\le l<64$, and by $5\cdot10^8 l^4 e^{-l}$ for $l\ge64$. In particular the larger derivative prefactor uses $4\cdot3\cdot32\cdot256\cdot26\cdot11\cdot13<5\cdot10^8$. Geometric summation using the first consecutive-shell ratio in each range gives the signed remainder interval. [Directed interval replay](check_ward_physical_displacement.py)

For **each** such finite $N$, the compact theorem for the original signed clover marks gives $g_N^*>0$ such that all six strict tests persist at every $0<g<g_N^*$. This gives the displayed negative physical Ward mass at *every* mass-cap-admissible period on $m=-32/N$ in its fixed-period weak-coupling interval. The lower bound on $N$ is explicit. A lower bound on $g_N^*$ covering a single $g^2=K/\log N$ remains open. Internal OpenAI Codex reviewers `scope_review` and `transfer_review` independently checked the finite-period enclosure and transfer inequalities, and the scaling-limit spin and zero-mode factors, respectively. The former used the expanded Wilson dispersion and a separate 42-digit interval sum.
