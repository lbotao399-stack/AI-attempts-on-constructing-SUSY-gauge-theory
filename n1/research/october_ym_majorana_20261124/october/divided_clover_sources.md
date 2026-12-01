# A uniform complex source ball for all six divided Wilson clovers

Issue 149, Wilson–Majorana B08/C14. Li Botao and OpenAI Codex, project input `631d2c14e08846b3c3264005c11ed463d05e5c73`. Take the original cubic regulators $3\mid N$, $g^2=4/\beta=K_0/\log N$ with fixed $K_0>0$, and the negative running mass $m=-12/(25\beta)$. At site $x$ let $B_c$ denote the original color vector of the four-leaf clover in plane $c$, in the six independent planes. Each leaf contributes its transported imaginary quaternion divided by two. Its source $J_c$ is a complex vector in that color frame. Write $Z(J)$ for the original signed Wilson–Majorana vacuum expectation of $\exp(\sum_c J_c\cdot B_c/g)$, normalized by its unmarked signed vacuum. The dot here extends the real color inner product bilinearly. Use $\|J\|^2=\sum_{c\;\mathrm{site\ clovers}}|J_c|^2$ with the Hermitian norm for this bound.

With $C=1+6\log2$, on all sufficiently large admissible periods, independently of the support or magnitude of the sources,
$$
 |Z(J)|\le (1+C_0e^{-c_0\beta^2})\,
                  \exp\!\left(C\sum_{c\;\mathrm{site\ clovers}}|\operatorname{Re}J_c|^2\right).
                                                                         \tag{1}
$$
The constants $C_0,c_0>0$ can depend on the fixed trajectory. In particular,
$$
 \|J\|\le(5\sqrt C)^{-1}
 \quad\Longrightarrow\quad
 |Z(J)-1|\le e/10,\qquad |Z(J)|\ge1-e/10 .                              \tag{2}
$$

**Local rotation.** At site $x$ set $a_x=\sum_{c\;\mathrm{planes\ at}\ x}|\operatorname{Re}J_c|^2$ and $A_x=\sum_{c\;\mathrm{planes\ at}\ x}|\operatorname{Re}J_c|\,|B_c|$. The positive absolute-Pfaffian law is invariant under independent Haar gauge transformations at all sites, including the fermion seams. At fixed fine field the clovers at $x$ acquire one common rotation. When $A_x>0$, use the weights $|\operatorname{Re}J_c|\,|B_c|/A_x$ on nonzero terms. Jensen bounds the exponential of the weighted sum of the normalized dot products by the weighted sum of their exponentials. For each individual term the rotated unit vector has uniform scalar projection on $[-1,1]$. Thus the local Haar integral is at most
$$
 \frac{\sinh(A_x/g)}{A_x/g}\le e^{A_x^2/(6g^2)} .
$$
At $A_x=0$ the integral is one. The series comparison follows from $(2k+1)!\ge 6^k k!$, since $(2k+1)(2k)\ge6k$ for $k\ge1$. The six projections need no mutual independence.

For the original plaquette price $Y_P=1-\operatorname{Re}U_P$, $|\operatorname{Im}U_P|^2\le2Y_P$. Squaring the four-leaf sum with its factor $1/2$ gives $|B_c|^2\le2\sum_{P\;\mathrm{leaves\ of}\ c}Y_P$. Write $T_x$ for the sum of the prices on the 24 face corners incident to $x$, with their original multiplicities. Then $A_x^2\le2a_xT_x$. For $a_x\le3/2$ the local exponent above is at most $\beta a_xT_x/12$. For $a_x>3/2$ the deterministic exponent satisfies
$$
 A_x/g\le\sqrt{\beta a_xT_x/2}\le a_x+\beta T_x/8 .
$$
After independent site rotations, these inequalities require only the deterministic stiffness reductions
$$
 s_P=\frac{\beta}{12}\sum_{x\;\mathrm{corners\ of}\ P}\min(a_x,3/2)
 \le\beta/2,\qquad
 \sum_{P\;\mathrm{plaquettes}}s_P/\beta
 =2\sum_{x\;\mathrm{sites}}\min(a_x,3/2).
$$
The [all-orientation transfer bound](arbitrary_plaquette_transfer.md) and the [inhomogeneous signed-to-absolute comparison](inhomogeneous_angular_frame_tails.md) give, in original signed-vacuum units, a prefactor $1+C_0e^{-c_0\beta^2}$ times $\prod_P(1-s_P/\beta)^{-3/2}$. Since $-\log(1-u)\le2(\log2)u$ on $[0,1/2]$, the resulting exponent is at most
$$
 \sum_{x:\,a_x>3/2} a_x+
        6(\log2)\sum_{x\;\mathrm{sites}}\min(a_x,3/2)
 \le C\sum_{x\;\mathrm{sites}}a_x .
$$
Taking the absolute value of the original complex integrand gives (1). The same derivation applies with a positive gauge-invariant undivided cofactor norm in the measure when using its own uniform tilted estimate. Its prefactor is the cofactor bound of the inhomogeneous comparison. A signed cofactor expectation has no vacuum normalization at its own zero.

**Connected correlations.** At finite regulator the divided clovers are bounded, so $Z(tJ)$ is entire in complex $t$. Its constant term is one and its linear coefficient vanishes by the original site rotations. For $J\ne0$ take the circle $|t|=(\sqrt C\|J\|)^{-1}$. Equation (1) bounds $|Z(tJ)|$ by $2e$ there for all sufficiently large $N$. Cauchy's bound and the geometric series starting in degree two give (2). On that ball choose the logarithm with $\log Z(0)=0$. For any positive integer $p$,
$$
 \left|\left.\frac{d^p}{dt^p}\log Z(tJ)\right|_{t=0}\right|
 \le p!\,[-\log(1-e/10)](5\sqrt C\|J\|)^p .
$$
The source family in (1)–(2) consists of the six linear clover insertions at every site of the original measure. The separated gluino-current sign and the full blocked source hierarchy retain additional insertions. [Independent clover and source check](divided_clover_sources_review.md)
