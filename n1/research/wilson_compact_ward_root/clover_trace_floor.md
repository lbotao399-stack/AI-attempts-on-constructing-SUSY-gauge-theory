# A global plaquette trace floor and a finite lower-mass source estimate

Wilson–Majorana B08/C14, [Issue 15][issue]. Li Botao with OpenAI Codex. Retain $N=3t\ge36$, $\beta=4\log N$, spatially periodic and temporally antiperiodic gluinos. The fundamental plaquette half-trace is $q_f$. The physical partition $Z_m$ uses the oriented Majorana Pfaffian at bare mass $m$. The gauge action is $\beta E$ with $E$ the sum of plaquette deficits $1-q_f$. Product Haar $dU$ has unit mass. Write $F_j(m)$ for the product of all paired singular values of the Wilson matrix except the $j$ smallest pairs. It bounds each undivided $2j$-row cofactor on orthonormal rows, through zeros of the matrix. [Cofactor convention and marked tilt, Eq. (2)][tilt]

## The four cubes incident to a plaquette

Fix one face $p$ with $q_p\le c$, $0\le c<1$. The geodesic distance of its holonomy from the identity in the unit quaternion sphere is $\arccos q_p$. On any of its four incident three-cubes, gauge-fix the four links transverse to $p$ to identity. They form a forest. The four bottom edges and the four corresponding top edges are oriented in the same cyclic order. The distance between each bottom edge and its top edge equals the angle of the corresponding lateral plaquette. By bi-invariance and the triangle inequality, the distance between the ordered bottom and top products is at most the sum of those four angles. Thus the other five face angles have sum at least $\arccos c$.

Decrease these five nonnegative angles until their sum equals $\arccos c$. For a pair of angles of sum at most $\pi$, replacing them by their mean decreases their total deficit by the cosine addition formula. Equivalently, a maximum of the sum of their cosines at total $\arccos c\le\pi/2$ occurs at the equal tuple by concavity. The other five deficits therefore sum to at least $5[1-\cos(\arccos(c)/5)]$. The four incident cubes have disjoint sets of five other faces. Each such face contains at least one of the two axes of $p$. Of the two corresponding thirteen-face families (the marked face and three other faces per cube containing the chosen axis), at least one has total deficit at least
$$
 D(c)=1-c+10[1-\cos(\arccos(c)/5)].                                \tag{1}
$$

For the normalized pure Wilson probability and $0<\lambda<1$, the [one-axis tilt][transfer] costs at most $\lambda^{-39/2}$ for those thirteen faces. A union over the two axis choices gives $2\lambda^{-39/2}e^{-(1-\lambda)\beta D(c)}$ for this face and at most $12N^4\lambda^{-39/2}e^{-(1-\lambda)\beta D(c)}$ for the event $\min_f q_f\le c$. Neither estimate assumes independence of plaquettes.

For fixed $0<b<77/100$, $|m|\le1/2592$ and $m\ge-b/\beta$, the same two bounds multiplied by $8(\beta/c_b)^j$ apply to $F_j(m)e^{-\beta E}dU/Z_m$ at sufficiently large $N$, for each fixed $j,\lambda$. Here $c_b>0$ is the clipping constant of the reduced-coupling estimate. Its proof bounds $F_j$ before restoring the actual couplings. The restore factor on the deficit event for the chosen family is at most $e^{-(1-\lambda)\beta D(c)}$, regardless of how the thirteen deficits are distributed. Taking the upper limit in $N$ before $\lambda\downarrow0$ gives
$$
 \limsup_{\substack{N\to\infty\\3\mid N}}\frac1{\log N}\log
 \sup_{\substack{|m|\le1/2592\\m\ge-b/\beta}}
 \frac{\int_{\min_f q_f\le c}F_j(m)e^{-\beta E}dU}{Z_m}
 \le4-4D(c).                                                       \tag{2}
$$
At $c=1/4$, $\cos(\arccos(1/4)/5)<29/30$. Indeed $16x^5-20x^3+5x>1/4$ at $x=29/30$, on its increasing branch above $\cos(\pi/5)=(1+\sqrt5)/4$. Thus $D(1/4)>13/12$, and the upper limit in (2) is strictly below $-1/3$. This controls the full signed-vacuum-normalized cofactor mass outside the region on which the [complete center-orbit expansion][local] applies with $c=1/4$. For an individual marked face the corresponding exponent in (2) is $-4D(c)$. In particular setting $c=0$ controls the error in replacing an individual clover leaf by its positive-half-trace lift, with its actual two fermion rows. At fixed sites a separated pair costs at most the sum of its two single-leaf errors times its bounded row factors.

## The assessed lower mass at the first cutoff

Let $\mathcal T$ be the event that for some spatial axis $i$, **every** one of the $N^2$ parallel coordinate $(0,i)$ two-tori contains a face with $q_f\le-1/2$. This includes a closed sheet of such faces of nonzero period in a temporal orientation. The following finite-cutoff inequality uses the original physical temporal axis throughout:
$$
 \left.
 \frac{\int_{\mathcal T}F_j(m)e^{-\beta E}dU}{Z_m}
 \right|_{N=36,\,m=-1/2592}<2^{-3650},
 \qquad j=0,1 .                                                    \tag{3}
$$

To prove it, put $\delta=1/2592$. For the canonical Wilson matrix $D_W(0)$ its Hermitian part $W$ is the nonnegative covariant Wilson Laplacian, for every gauge field with the physical seam. Then
$$
 D_W(+\delta)^\dagger D_W(+\delta)
 -D_W(-\delta)^\dagger D_W(-\delta)=4\delta W\ge0,
 \qquad \sigma_{\min}(D_W(+\delta))\ge\delta.
$$
The first inequality orders each singular value by the min–max theorem. The second follows by applying the Hermitian-part bound to a unit vector. Hence $F_j(-\delta)\le\delta^{-j}p_{+\delta}$, where $p_{+\delta}$ is the positive-mass Pfaffian in the original orientation. Its sign follows by continuing the nonsingular matrix to large positive mass. No division by a negative-mass background Pfaffian takes place.

In the [canonical thermal Fock density, Eqs. (1)–(6)][mass], the mass-independent congruence acts on products of $b_i+m$ over unoccupied modes, $1\le b_i\le7$. Every such product increases by a factor at most $[(1+\delta)/(1-\delta)]^{6N^3}$ from $-\delta$ to $+\delta$. The mass-independent transfer convolution preserves this order in its $K^{1/2}vF_m^{\rm can}K^{1/2}$ representation. Eigenvalue comparison and taking the trace of the $N$th power give
$$
 0< Z_{+\delta}/Z_{-\delta}
 \le[(1+\delta)/(1-\delta)]^{6N^4}.
$$
This is a comparison of the physical thermal partitions. Its volume cost must be retained.

For a specified temporal orientation there are $N^{2N^2}$ choices of one face per parallel two-torus. They are distinct temporal faces for the actual transfer. Lower their couplings to $\beta/6$. Under $p_{+\delta}e^{-\beta E}dU/Z_{+\delta}$ the probability all have $q_f\le-1/2$ is at most $(6\sqrt6\,N^{-5})^{N^2}$ by positivity and the [signed temporal partition tilt][transfer]. The exponent uses $(3/2)(5/6)\beta=5\log N$. Consequently the left side of (3) is bounded, at any such $N$, by
$$
 3\delta^{-j}
 \left(\frac{1+\delta}{1-\delta}\right)^{6N^4}
 (15/N^3)^{N^2}.                                                   \tag{4}
$$
At $N=36$, $(2593/2591)^{1296}<11/4$ and $6N^4=1296\cdot7776$. Direct integer comparison gives $3\cdot2592\,(11/4)^{7776}(15/36^3)^{1296}<2^{-3650}$. This proves (3). For the unsigned vacuum at bare zero one can also apply the [temporal tilt][transfer] directly. For the event defined with threshold zero instead, $\lambda=1/8$ gives $\Pr_{m=0}(\mathcal T_{0})\le3(16\sqrt2\,36^{-3/2})^{1296}<3\cdot9^{-1296}$, since $p_0\ge0$ by pointwise continuity from $m>0$. These finite results require no seam rotation or asymptotic clipping constants. Equation (4) grows at large $N$ for fixed $\delta$ because its volume exponent then dominates the area exponent. The uncut contribution to the negative Ward numerator at $N=36$ and its extension to all required periods remain open.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15
[tilt]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/separated_center_ward_covariance.md
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md#L31-L56
[mass]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md
[local]: local_center.md
