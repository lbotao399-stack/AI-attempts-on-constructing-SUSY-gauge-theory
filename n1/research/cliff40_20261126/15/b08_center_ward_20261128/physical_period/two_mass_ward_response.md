# Independent response of the original signed rows to gauge weights

Issue 149, B08.3, Wilson–Majorana. Li Botao, human operator. OpenAI Codex, calculation. Input `eff738f`. Use the two original spin projections of each of $C=(c_1,c_2)$, $T=(\tau_1,\tau_2)$ and $S=(s_1,s_2)$ at $t=N/3$ on $3\mid N$, $N\ge36$. All link weights below are independent of the bare mass. Each history has its own link integral.

Fix two opposite nonzero bare masses $\pm m$, $0<m\le1/25$. At any fixed positive Wilson stiffness the twelve **raw** row integrals at these two masses admit independent infinitesimal variations. They also admit every sufficiently small prescribed finite variation. The change of the fundamental gauge weight can be smooth, gauge and spacetime-translation invariant, supported in the gauge, translation and link-center saturation of any nonempty open set. The two vacuum integrals and, in fact, all vacuum integrals at every bare mass are preserved exactly. One can simultaneously preserve their joint integrals against any bounded function of the entire adjoint field and the fundamental links in any single cyclic time slab of width less than $t-3$. Here width counts the temporal span of link endpoints. The radius of the attainable row neighborhood can depend on the period, stiffness, masses and chosen open set.

## Six original rows at one mass

For a fine fundamental field take its complete translation-averaged, vacuum-multiplied row functions with the Wilson action weight left out. Each is a real analytic function on the connected compact product of link groups. Indeed each is an integrated Grassmann polynomial, including at singular Wilson matrices. Gauge transformations and translations preserve the average. To test a linear relation use the invertible small Cartan fields in the [original four-leaf pulse calculation](../reviews/pulse_orbit_mass.md#original-clovers-and-spin-traces). There the normalized row is the free neutral-color contraction.

Use wave number $p=2\pi/3$ or the largest lattice wave number strictly below $\pi$. In the cited propagator put $a=2+m-\cos p$, $c=\cosh E=(a^2+1+\sin^2p)/(2a)$, $y=2\sinh E$ and $d=2(a-c)$. Here $m$ in the formulas can take either sign. Its even and odd image sums obey
$$
 \frac{dJ_u}{V_u}=\frac{d}{y}\tanh((N-2u)E/2),
 \qquad (y/2)^2=(d/2)^2+\sin^2p .
$$
The momentum $2\pi/3$ has $0<d/2<1$ and $0<d/y<4/5$. At the higher momentum $|\sin p|<1/5$, $a>29/10$ and $d/2>1$, so $d/y>49/50$. Both have $E>\log 2$ and $\tanh((N-2t)E/2)>99/100$. Indeed $2\pi/N\le\pi/18$, $\cos(\pi/18)>59/60$ and $t\ge12$. The formula for $c$ gives $c>5/4$ at each momentum.

Use first the pure electric pulse carried by temporal links, with spatial angle increments $\arcsin[\varepsilon v_l\sin(pj)]$ on slice $l$ at spatial index $j$. The four leaves give the temporal profile $(v_l+v_{l-1})/2$. Let $H(u)$ be its cyclic autocorrelation with uniform time-origin probability. The common nonzero spatial and spin normalization drops out of the following rank test. The electric mass-row direction at lag $u$ is $(dJ_u,-V_u)H(u)$ and the mixing row is the centered difference of $(-V_u,dJ_u)H(u)$. Its supercurrent is $S=-T$. These directions follow from the two traces in the cited pulse calculation, or from $\tau_1=\partial c_2$, $\tau_2=\partial c_1$ on pure electric fields. Choose $v$ equal to one at $0$ and at one of $t-1,t,t+1$, and zero elsewhere. At the three indicated lags the three autocorrelation vectors form the matrix
$$
 4N\,[H(u)]=
 \begin{pmatrix}2&1&0\\1&2&1\\0&1&2\end{pmatrix},
 \qquad \det(4N[H(u)])=4.
$$
Their linear span isolates each of the three lags. At fixed momentum the two mixing vectors at $t-1,t+1$ have different ratios $dJ_u/V_u$ by strict monotonicity of the hyperbolic tangent. At $t$ the two momenta give different ratios by the bounds above. Thus the pure electric fields span the four coordinates $(C,T)$ at $S+T=0$.

For a pure static magnetic Cartan wave the direction of $S+T$ is $(-y^2J_t,-dV_t)$. The ratio of its components in second-over-first order is $(d/y)\coth((N-2t)E/2)$. At the first momentum it is below $80/99$, at the second it is above $49/50$. This supplies the last two independent coordinates. All six directions survive arbitrary sufficiently small nonzero pulse amplitudes since the temporal and spatial clover sines in this construction are exact. Translation averaging or taking either sign of the test mass preserves the argument.

## Separating the sea at the two masses

Multiply every temporal link of a Cartan probe by the same Cartan element with charged adjoint phase $\phi/N$. Every plaquette and every neutral propagator stays fixed. The normalized six-row vector at either mass is therefore constant as $\phi$ varies. The two unnormalized vectors have the distinct oriented Pfaffian factors of their respective seas.

At zero pulse, on each spatial momentum $k$ and charged color the determinant factors depending on the twist have the zeros of $\cosh(NE_k)+\cos\phi$, with
$$
 2a_k\cosh E_k=a_k^2+1+\sum_{\substack{i=1,2,3\\\mathrm{spatial\ axes}}}\sin^2 k_i,
 \qquad a_k=1+m+\sum_{\substack{i=1,2,3\\\mathrm{spatial\ axes}}}(1-\cos k_i).
$$
Indeed the temporal determinant factor at each shifted antiperiodic momentum is a power of $2a_k(\cosh E_k-\cos k_0)$, and the product over that temporal grid is proportional to $\cosh(NE_k)+\cos\phi$. The other charged color reverses $\phi$, giving the same factor. The neutral determinant is twist independent. The nearest zero to the real axis has imaginary part of absolute value $N|\log(1+m)|$. For $a_0=1+m$ and $B=\sum_{i\ {\rm spatial\ axes}}(1-\cos k_i)$ one has
$$
 2a_0a_k(\cosh E_k-\cosh E_0)
 =(a_0^2+2a_0-1)B+
 a_0\!\left[B^2-\sum_{\substack{i=1,2,3\\\mathrm{spatial\ axes}}}(1-\cos k_i)^2\right]>0
 \quad(k\ne0).
$$
The inequality holds on $|m|\le1/25$. Since $-\log(1-m)>\log(1+m)$ for $m>0$, the two flat determinants cannot be proportional in $\phi$. Proportional Pfaffians would give proportional determinants on squaring. Hence two real twists arbitrarily close to zero give an invertible two-by-two matrix of Pfaffian values, by analyticity and the invertible antiperiodic flat operator. Fix such twists. Continuity preserves its determinant at sufficiently small amplitude on each of the finitely many Cartan probes above.

Any joint linear relation between the twelve raw row functions now gives, at each probe, two independent equations in its two mass contributions. Each must vanish separately. The six directions at each mass prove independence. A real analytic relation that holds on any nonempty open portion of the full link group holds everywhere. Thus the twelve functions remain linearly independent on every such portion.

## Preserving the original adjoint field and short-slab marginals

In this paragraph $W$ is the positive Wilson link weight and $f_i$ ranges over those twelve raw, translation-averaged functions before multiplication by $W$. Let $\psi\ge0$ be a smooth gauge-, translation- and link-center-invariant bump positive on a nonempty open set within the allowed saturation. It can be obtained by averaging a nonzero nonnegative bump on the original open set. The real matrix with entries $\int \psi f_i f_j\,dU$ in product Haar measure is positive definite by the independence just proved. To obtain any small prescribed vector of row changes, solve this matrix equation for its twelve real coefficients and add $\psi\sum_i a_i f_i$ to $W$. The change is linear in every original one-history integral. Compactness and $\min W>0$ ensure that the perturbed weight stays positive for sufficiently small data. Equivalently this is a single positive multiplier of the original weight.

On the orbit of independent fundamental-link center signs each term of $f_i$ is a character given by the product of the two marked elementary plaquette boundaries. This follows by expanding both original four-leaf clovers. The adjoint fermion matrix and its complementary minor are center invariant. Source and sink leaves have disjoint link boundaries, at temporal distance at least $t-3$, including the centered time shifts. For any specified short slab at least one entire boundary lies outside it. Summing over a link sign on that boundary kills the term, also after multiplication by $\psi$, any vacuum Pfaffian at any mass, any adjoint-field test, and any test of the fundamental links of that slab. Haar invariance gives zero change of their integrals. This is termwise for every spatial and time translate. The same argument covers an additional Markov observation whenever its likelihood given the fine field depends only on these listed variables. The norm of this variation relative to $W$ has no cutoff-uniform bound here.

## The actual October output on three tenths of the time circle

For a history of $h$ fitted October steps use the published factors $L_i$, patch indices $J_i$, periods $N_i$, block products $P_i=L_1\cdots L_i$ and ancestry radius $H=\sum_{i=1}^hP_i(J_i+3)$ of the [October tag calculation](../reviews/october_local_plaquette.md#propagation-to-the-actual-fine-cutoff). Any bounded joint observable of **all spatial links and temporal edges with both endpoints in one terminal time slab of width $d$** has a pulled-back likelihood of fine temporal span at most $P_h d+2H$. This holds for arbitrary spatial winding: at each step integrate the unused outgoing links, then sum their unused predictor tags and endpoint frame tags with their original normalized conditional laws. For each retained edge all possible predictors depend only on its endpoint boxes and the straight connector. Taking the union over spatial sites leaves the same temporal bounds, also across the periodic spatial seams. Earlier steps apply to the resulting joint function. The calendar gives
$$
 \frac{2H}{N}\le\frac{3(J_h+3)+3/2}{N_h}
 \le\frac3{100}+\frac{3}{2N_h},\qquad N_h\ge700 .
$$
For $d\le3N_h/10$ and $h\ge2$, $N\ge9N_h$, so
$$
 t-P_h d-2H\ \ge N\left(\frac1{300}-\frac{3}{2N_h}\right)
 \ \ge\frac{N}{840}>3.
$$
For $h=1$ the exact ratio $2H/N=2(J_1+3)/N_1\le1/50$ gives $t-P_1d-2H\ge N/75>3$. Thus the same twelve fine-source variations preserve **the complete marginal of every such terminal slab, jointly with the full fine adjoint field**, for every bare sea mass. This applies to the October gauge push of the vacuum using the published branches. Integrating a marked push over its entire output still returns the original fine row and hence its prescribed variation. These conclusions concern one slab at a time; observing disjoint slabs together can access both clover characters.

The center cancellation against a pulled-back mark and its integral against the actual October pushed source are formalized in [two Lean declarations](../OctoberInvisibleSlab.lean). Their clean and release builds produced [identical objects](../invisible_slab_receipt.json). The endpoint signs at the undeformed Wilson weight remain open. [Period-45 application](running_mixture.md) · [Independent row and mixture review](../reviews/two_mass_ward_response_scope.md)
