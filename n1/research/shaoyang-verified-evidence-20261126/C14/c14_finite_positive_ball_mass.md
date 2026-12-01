# C14: positive thermal Pfaffian ball has a quantified, very small mass lower bound

Use the actual finite $3^4$ thermal Wilson stencil, the original Haar product over fundamental links, the positive calibration of the physical Majorana Pfaffian, and the four frozen finite backgrounds previously checked in [c14_stage30_gapped_thermal_replay.md](c14_stage30_gapped_thermal_replay.md). The calculation gives a genuine lower bound under a specified finite positive ensemble, not a bound on the original average sign or an estimate from samples.

## Exact Haar mass after removing tree gauge directions

Let $\varepsilon=3/500$. Fix a spanning tree of the actual nearest-neighbor connected periodic lattice and a root. The link gauge-field change of variables to tree transports from the root and gauge-fixed links off the tree is triangular, with left/right Haar multiplication on the off-tree links conditional on the tree links. Under product Haar the off-tree links are independent Haar. In tree gauge compare the frozen fixture and a variable configuration on the off-tree links only; their tree links are all identity. The event $\mathcal B$ restricts every off-tree adjoint link to operator distance $\varepsilon$ from its own frozen comparison. The target Pfaffian sign and Wilson action are gauge invariant, so this gauge-saturated event lies inside the positive class from the earlier link-perturbation proof. This cutting of independent coordinates does not require integrating an approximation to the gauge-fixed density.

For fundamental SU(2), if the relative eigenangles are $\pm\theta$, the adjoint distance from identity is $2|\sin\theta|$. The Haar class angle density is $(2/\pi)\sin^2\theta$ on $[0,\pi]$. With $\alpha=\arcsin(\varepsilon/2)$, the operator ball includes both fundamental center caps and has exact Haar mass
$$
 p_\varepsilon=\frac{2\alpha-\sin(2\alpha)}{\pi}.
$$
The $\sin\theta\ge 2\theta/\pi$ bound on the first cap, center symmetry, and $\alpha\ge\varepsilon/2$ give $p_\varepsilon\ge 2\varepsilon^3/(3\pi^3)>2\varepsilon^3/[3(22/7)^3]$. For $V=81$ sites and $E=4V$ oriented-positive links,
$$
 \mathrm{Haar}(\mathcal B)=p_\varepsilon^{E-V+1}=p_\varepsilon^{244}.
$$
This is the mass of a particular tree-gauge product event; no disjointness or sum over the four fixtures is assumed.

## Bound under the specified finite absolute-Pfaffian law

Write the bare Wilson gauge factor as $w(U)=\exp[-\beta\sum_p (1-\Re\operatorname{tr}(U_p)/2)]$ with $\beta\ge0$ absorbing the overall coupling/action convention, and $N_p=6V$. The exact plaquette price is in $[0,2]$. For $|m|\le1/2592$ use
$$
 \gamma=\frac1{20}-\frac1{2592}-8\varepsilon>0,\qquad M=8+\frac1{2592}.
$$
On $\mathcal B$ the proved real-part bound implies $\sigma_{\min}(D_W)\ge\gamma$; there all Pfaffians are positive. On the entire compact space $\|D_W\|\le M$: each direction combines a forward unitary shift in one spin projector and its inverse in the other orthogonal spin projector, hence its combined shift is unitary and the difference from identity has norm at most two. The charge matrix is unitary in the original convention and the normalized Pfaffian modulus is the square root of $|\det D_W|$. With $12V$ Wilson degrees,
$$
 |P|\ge\gamma^{6V}\ \text{on }\mathcal B,\qquad |P|\le M^{6V}\ \text{everywhere}.
$$
Normalize the exact positive law $\mu_{\mathrm{abs}}=w|P|\,dU/Z_{\mathrm{abs}}$, without substituting it for the signed ensemble. Then
$$
 \mu_{\mathrm{abs}}(\mathcal B)\ \ge\
 p_\varepsilon^{E-V+1}e^{-2\beta N_p}(\gamma/M)^{6V}.
$$
If a different bare action is intended, replace $2\beta N_p$ by a rigorously verified oscillation bound $\sup S-\inf S$; the displayed numerical constants assume the stated plaquette normalization. At $3^4$ the explicitly rational prefactor obtained by inserting the lower bound for $p_\varepsilon$ is about $10^{-3829.25}$, before $e^{-972\beta}$. This figure is the size of **the lower bound**, not a claim that the actual event mass is comparably small. It therefore cannot imply that the positive sign sector has mass greater than one-half, let alone a cutoff-uniform margin. The center/gauge orbit alone has no sampling weight; the off-tree balls are what give nonzero measure.

## Estimator variance if the actual absolute law can be sampled

For independent exact $\mu_{\mathrm{abs}}$ draws, let $s(U)=\mathrm{sgn}P(U)$ and $\bar s_n$ be its sample mean. The zero set has no absolute-law mass. If $A=Z/Z_{\mathrm{abs}}>0$, then
$$
 \mathbb E\bar s_n=A,\qquad
 \operatorname{Var}(\bar s_n)=\frac{1-A^2}{n},\qquad
 \frac{\operatorname{Var}(\bar s_n)}{A^2}=\frac{A^{-2}-1}{n}.
$$
For confidence $1-\alpha_0$, Hoeffding for values in $[-1,1]$ gives $|\bar s_n-A|\le h=\sqrt{2\log(2/\alpha_0)/n}$. A finite rigorous upper interval for $Z_{\mathrm{abs}}/Z$ requires $\bar s_n-h>0$, in which case it is bounded above by $1/(\bar s_n-h)$. This formula assumes independent samples from the actual finite law; no such sampling or mixing result is claimed here. In particular the four E07 fixtures and their perturbation balls are neither unbiased samples nor evidence for any value of $A$.

### Numeric replay

~~~python
from fractions import Fraction as F
from math import log10
V,E,Np=81,324,486
eps,d=F(3,500),F(1,2592)
gamma=F(1,20)-d-8*eps
M=8+d
p0=2*eps**3/(3*F(22,7)**3)
assert (E-V+1,6*V)==(244,486)
assert gamma==F(523,324000) and p0==F(3087,665500000000)
log10prefactor=(E-V+1)*log10(p0)+(6*V)*log10(gamma/M)
print(gamma,M,p0,round(log10prefactor,6))
~~~

Observed: 523/324000 20737/2592 3087/665500000000 -3829.246155.

## Reconciled exact two-cap enclosure and sharpened Wilson weight

For clarity the normalized class density is already $(2/\pi)\sin^2\theta$, so summing the two caps gives just $(4/\pi)\int_0^\alpha\sin^2\theta\,d\theta$, not double that. At $\varepsilon=0.006$, the leading term is $\varepsilon^3/(6\pi)$ and the fully enclosed cap probability is
$$
 0.0000000114591868424865757
 \ \le p_\varepsilon\le\
 0.0000000114591868424865758.
$$
Any value near $2.2918\times10^{-8}$ for this same distance and radius double counts the caps and must not be used. The earlier conservative lower bound $3087/665500000000$ remains valid. The new [exact rational replay](c14_haar_ball_center_average.py) transforms the cap integral using $x=\sin\theta$, sums the positive binomial series of $(1-x^2)^{-1/2}$ with an explicit geometric remainder, and bounds $\pi$ by Machin's identity with outward alternating arctangent intervals. [Recorded output](c14_haar_ball_center_average.log).

For the precise bare Wilson action stated above, there is a sharper bound using the **same** law. After fixing the spanning tree, condition on the adjoint values of the $244$ off-tree links. Their fundamental center choices are independent uniform signs from product Haar. The Pfaffian modulus and the event $\mathcal B$ depend only on adjoint links. For fixed lifts write $a_p=\operatorname{Re}\operatorname{tr}U_p/2\in[-1,1]$ and $\chi_p=\prod_{e\in p\setminus\mathrm{tree}}s_e$. Each plaquette has at least one off-tree link, since a tree contains no cycle and the four plaquette links are distinct on this $3^4$ geometry. It follows that $\mathbb E_{\mathrm{center}}\chi_p=0$. Each $s_e$ is used in at most six different plaquettes. Consequently
$$
 e^{-\beta N_p}\le \mathbb E_{\mathrm{center}}w
 \le e^{-\beta N_p}\prod_p
   \left(\mathbb E_{\mathrm{center}}e^{6\beta a_p\chi_p}\right)^{1/6}
 \le e^{-\beta N_p}\cosh(6\beta)^{N_p/6}.
$$
The lower bound is Jensen. For the middle inequality integrate the independent sign variables one at a time. At each step at most six factors depend on the chosen variable; apply Hölder with each exponent six, padding with factors one. Repeating yields exactly the product of full sixth-moment norms. The geometry check in the replay confirms $80$ tree edges, $244$ off-tree signs, and maximum plaquette incidence six. Conditioned center averaging here is an exact identity inside both the original numerator and denominator, not a change of the Wilson action.

Thus the bound improves to
$$
 \mu_{\mathrm{abs}}(\mathcal B)
 \ \ge\ p_\varepsilon^{244}(\gamma/M)^{486}\,\cosh(6\beta)^{-81}.
$$
Using the outward lower cap value, the prefactor is approximately $10^{-3733.41144}$ before the action-dependent penalty. This is a stronger lower bound, not an estimate of the event's true mass and still not sufficient for average-sign control. The argument does not apply unchanged to additional couplings that break the stated center-pencil factorization or introduce a different incidence count.
