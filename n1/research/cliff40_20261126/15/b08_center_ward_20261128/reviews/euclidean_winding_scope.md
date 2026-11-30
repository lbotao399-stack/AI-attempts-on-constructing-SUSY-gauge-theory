# Euclidean decay and four signed spin seams

Independent scope review for Issue 149. Set $u=4803/10000$, $d=u/\beta$ and let $P$ project onto the defective sites of the original [signed Wilson–Majorana repair](../physical_period/signed_temporal_decay.md). The repaired operator is $A=D_m+dP$. For its unitary spin twists, $W$ denotes the corresponding four-dimensional covariant Wilson half-Laplacian. The same open boxes give $W+dP\ge dI$ for all twists, since their flat spin phases are removable on each box.

**An exact bound for a nonconstant tilt.** Let $v_\mu\ge0$ with $\sum_\mu v_\mu^2=1$, and permit any real forward tilt increments $|h_{x\mu}|\le\alpha v_\mu$, $\alpha\ge0$. A unitary phase may remain anywhere on a bond. On that bond put $p=\psi_x$ and let $q$ be $\psi_{x+\hat\mu}$ transported to $x$. The change of Hermitian Wilson form is $-\operatorname{Re}(p^\dagger Bq)$, where $B=(\cosh h_{x\mu}-1)I\pm\gamma_\mu\sinh h_{x\mu}$. The sign depends on the forward-hop convention. Exactly,
$$
-\operatorname{Re}(p^\dagger Bq)
=-\tfrac12(p^\dagger Bp+q^\dagger Bq)+\tfrac12(q-p)^\dagger B(q-p).
$$
The scalar on-site cost is at most $\sum_\mu[\cosh(\alpha v_\mu)-1]\le\cosh\alpha-1$, by the even power series. At each site the coefficient of $\gamma_\mu$ is the average of the two incident signed hyperbolic sines. Its absolute value is at most $v_\mu\sinh\alpha$ by convexity. The Hermitian Clifford relations bound the norm of their spin sum by $\sinh\alpha$. The least eigenvalue of $B$ is $e^{-|h_{x\mu}|}-1$. Since the sum of the bond gradient squares divided by two is precisely $W$, the tilted operator obeys
$$
\operatorname{Re}A_{\rm tilted}
\ge e^{-\alpha}W+dP+[m-(e^\alpha-1)]I
\ge\theta W+[m+(e^{-\alpha}-\theta)d-(e^\alpha-1)]I
$$
for $0\le\theta\le e^{-\alpha}$. The last inequality also uses $e^{-\alpha}-\theta\le1$ in front of $dP$.

For $0\le b<u$ and $-b/\beta\le m\le0$ choose $\alpha=(u-b-\varepsilon)/\beta$ with $0<\varepsilon<u-b$. The scalar floor is at least $(\varepsilon-\theta u)/\beta+O(\beta^{-2})$. Hence it exceeds $\eta/\beta$ with $\theta,\eta>0$ small and fixed. At fixed $m>0$ in the source mass range, choosing $\alpha=\log(1+m)+c/\beta$ gives the limiting floor multiplied by $\beta$ equal to $u/(1+m)-u\theta-(1+m)c$. Every $c<u/(1+m)^2$ is admissible by a suitable choice of $\theta,\eta$.

**Two marked sites.** For source $y$ and sink $x$ let $D_\mu$ denote their shorter circular distance in coordinate $\mu$, and put $D=(\sum_\mu D_\mu^2)^{1/2}$. For $D>0$ tilt by the periodic function $\alpha\sum_\mu(D_\mu/D)d_N(\,\cdot{}_\mu,y_\mu)$, where $d_N$ is distance on the period-$N$ circle. The external difference is $\alpha D$ and each internal defect coordinate cancels in its bordered determinant. The four-dimensional single-site heat bound and the repair polynomial's minimum-modulus division therefore give the original absolute two-gluino coefficient in signed-vacuum units bounded by $C_{\theta,\eta}e^{-\alpha D}$. For $D=0$ use zero tilt. Physical vacuum zeros are included. Extended profiles of these insertions may be summed with their original coefficients.

At $t=N/3$ dropping sinks with centered spatial displacement of Euclidean length at least $rN$ has upper logarithmic rate $-(u-b)\sqrt{1/9+r^2}$ at speed $N/\beta$. The number of sites and bounded clover contractions have zero logarithmic cost at this speed. For complex spatial momentum choose the finite Fourier polynomial on centered representatives of the spatial displacement, fixing either sign at ties. If $\beta|\operatorname{Im}\boldsymbol p|\le s<u-b$, the elementary inequality
$$
c\sqrt{t^2+|\boldsymbol x|^2}-s|\boldsymbol x|\ \ge\ t\sqrt{c^2-s^2}
\qquad(c>s)
$$
applied with $c=u-b-\varepsilon$ and then $\varepsilon\downarrow0$ gives the rate $-\sqrt{(u-b)^2-s^2}/3$. Centered representatives matter because a nonreal momentum has no periodic character on the finite torus.

**Dirac windings.** Insert complex fugacities $w_\mu$ on the four seams of the cubic torus, with inverse factors on reversed edges. For real seam signs every repaired oriented Pfaffian is positive by continuation to large positive mass. On the unitary twist torus the Dirac determinant is positive by strict accretivity and $\gamma_5$-Hermiticity. Distribute each log modulus evenly along its axis. The exact tilt estimate proves invertibility throughout $\|\log|w|\|_2\le N\alpha$. Here $\log|w|$ denotes the vector of the four log moduli. Positivity on the unitary torus gives zero winding around each generator and thus a single-valued logarithm of the repaired determinant there and throughout this domain.

The four logarithmic derivatives are bounded by $C_\eta N^3\beta e^\alpha$ by the trace formula with equally distributed complex twists. For a nonzero Laurent mode $k\in\mathbb Z^4$ take the integration radii $\log|w|=N\alpha k/|k|$. Pick a derivative in any coordinate with $k_\mu\ne0$. Its Laurent bound divided by $|k_\mu|$ gives the log determinant coefficient at most $C_\eta N^3\beta e^{-N\alpha|k|}$. On the smaller domain with $\alpha'=\alpha-\delta/\beta>0$, $\delta>0$, summing over the lattice modes gives $\det A_w/\det A_{\rm ref}=1+o(1)$ uniformly. The reference is the original three periodic spatial and antiperiodic temporal spin signs.

Use the ordinary complex defect variable $z$ in $A_w-zdP$. Its determinant normalized by $\det A_{\rm ref}$ on each fixed disk in $z$ has the Dirac minor bound $e^{C(1+dv)}$ throughout the smaller twist domain, where $v$ is the number of defective sites. This is the diagonal-update expansion of the [one-seam proof](../physical_period/signed_winding.md). In a once-bordered determinant from $y$ to $x$, undoing the uniform diagonal similarity contributes $e^{-(\log|w|)\cdot(x-y)/N}$, for the convention in which forward motion across the cut contributes $w_\mu$. Cauchy's estimate along $Nk+x-y$ gives $e^{-\alpha'|Nk+x-y|}$. Reversing that convention reverses the Laurent label. For parity $a\in\{0,1\}^4$, summing all $k\equiv a\bmod2$ gives a fixed prefactor times
$$
e^{-\alpha' L_a(r)},\qquad
L_a(r)=\min_{\substack{k\in\mathbb Z^4\\ k\equiv a\bmod2}}|Nk+r|,\qquad r=x-y .
$$
The endpoints here use lifts in the chosen seam cell. Changing a lift by $Ne_\mu$ shifts the parity label by $e_\mu$. The prefactor is uniform because the sum of $e^{-|k+r/N|}$ over the integer lattice is bounded uniformly in $r$, and $L_a(r)/N\le2$. In the unmarked determinant use $r=0$, so $L_a(0)=N\sqrt{|a|_1}$, with $|a|_1$ the number of its nonzero bits.

**Majorana restoration.** For a real seam vector $\sigma\in\{\pm1\}^4$ write $F_\sigma(z)$ and $p_\sigma(z)$ for its oriented vacuum and undivided two-row polynomials, both divided by the same positive reference auxiliary Pfaffian. The Dirac estimates just proved apply to $F_\sigma^2$ and $F_\sigma p_\sigma$ by the finite determinant identity. Let $f_a$ denote the Walsh coefficient of $F$, with the average over all sixteen sign vectors and character $\prod_\mu\sigma_\mu^{a_\mu}$. Each normalized $F_\sigma(0)=1+o(1)>0$ by the determinant comparison and orientation.

First bound $F_\sigma-F_\tau$ on a fixed outer disk by dividing the estimate for $F_\sigma^2-F_\tau^2$ by $F_\sigma+F_\tau$ on a larger minimum-modulus circle. The latter sum is uniformly positive at the defect value zero, and every fixed-disk upper bound costs $e^{C(1+dv)}$. The Dirac difference has only nonzero Walsh modes. Consequently each $f_a$, $a\ne0$, on the outer disk has the bound $e^{-\alpha'N+C(1+dv)}$. For every $a\ne0$ use
$$
2f_0 f_a=\widehat{F^2}_a-
\sum_{\substack{b\in\{0,1\}^4\\b\ne0,a}}f_b f_{a\oplus b},
$$
where $\oplus$ is coordinatewise addition modulo two. The products have cost at most $e^{-2\alpha'N+C(1+dv)}$, sufficient for all $\sqrt{|a|_1}\le2$. Since $f_0(0)=1+o(1)$, a second minimum-modulus division and maximum principle recover $e^{-\alpha'N\sqrt{|a|_1}+C(1+dv)}$ on any smaller fixed disk, also at zeros of individual physical Pfaffians.

For the marked polynomial put $M=Fp$ on the sixteen real seams. A separate bound on each $p_\sigma$ follows on a fixed disk by dividing $M_\sigma$ by $F_\sigma$ on a larger circle. The exact pointwise identity
$$
f_0^2 p=f_0 M-(F-f_0)M+(F-f_0)^2p
$$
then suffices. In Walsh mode $a$ every term in the single convolution pays at least $L_a(r)$, since $N\sqrt{|b|_1}+L_{a\oplus b}(r)\ge L_a(r)$ by the Euclidean triangle inequality. Each term in the double convolution pays at least $2N\ge L_a(r)$. Take the preceding scalar divisions on nested fixed disks large enough to retain these estimates on a final circle between radii one and two. Division there by $f_0^2$ and the maximum principle bound the physical marked polynomial at $z=1$ by $e^{-\alpha' L_a(r)+C(1+dv)}$. The integrated defect moment is $1+o(1)$ and the physical signed vacuum is at least $(1-o(1))Z_{\rm aux}$. This preserves the Euclidean winding rate for absolute parity-projected coefficients through singular seams.

An independent rational test checked the midpoint identity on 192 directed bonds with noncommuting orthogonal color transports, and the convolution identity for all nonzero parities in 100 rational sixteen-seam arrays. The analytic results give upper rates for the physical correlators and winding contributions.

Signed by OpenAI Codex, independent scientific scope reviewer for Li Botao, November 30, 2026.
