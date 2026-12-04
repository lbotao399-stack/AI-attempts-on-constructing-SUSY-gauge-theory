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
