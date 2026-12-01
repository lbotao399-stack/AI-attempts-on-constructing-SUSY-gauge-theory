# Absolute Pfaffian pressure from small fundamental plaquettes

Li Botao, human operator. OpenAI Codex `scope_review`, Wilson–Majorana B08/C14, [Issue 107][issue]. Input `f9f582cc`. At $m=-d$ with $0<d_0\le d\le1/2592$, take the original $N=3t\ge36$, $\beta=4\log N$, $V=N^4$. Write $p$ for the oriented physical Pfaffian with the original temporal antiperiodic seam and $p_*$ for its [regular version](regular_reference_ward_moments.md) using only the smooth adjoint curvature mask. Their absolute partitions, $Z_{\rm abs}$ and $Z_*$, use the same fundamental links and Wilson weight $e^{-\beta E}$. The [November absolute source norm][norm] motivates controlling the positive comparison cost. For sufficiently large $N$,
$$
 0\le \log (Z_*/Z_{\rm abs})\le C_{d_0}V/\beta.                       \tag{1}
$$
The proof first controls the cost of restricting *every* fundamental plaquette under the pure probability.

## A periodic pure gauge restriction

Write $\|I-U_p\|$ for the fundamental operator-norm chord of the plaquette holonomy. Its square is $2(1-\operatorname{tr}U_p/2)$. For a fixed $0<\rho<1$ let $\mathcal A_\rho$ be the event that every such chord is at most $\rho$. If $s$ is the pure Wilson stiffness with $|s-\beta|\le C_0$, there exist $c_\rho>0$ and $C_{\rho,C_0}$ such that
$$
 -\log {\mathbb P}_{N,s}(\mathcal A_\rho)
       \le C_{\rho,C_0} V e^{-c_\rho\beta}.                              \tag{2}
$$
This is a bound on the logarithmic cost of simultaneous admissibility, per site.

Choose a periodic box with all four side lengths $b=\lfloor e^{\kappa\beta}\rfloor$, with $0<\kappa<\min(1/8,\rho^2/512)$. The [pure temporal plaquette moment, equation (4)][tilt], applied with coefficient $s/2$ and an axis of that plaquette as time, gives $\mathbb E\exp[(s/2)(1-\operatorname{tr}U_p/2)]\le 2^{3/2}$. On the $b$-torus the probability of any chord exceeding $\rho/2$ is therefore at most $6b^4 2^{3/2}e^{-s\rho^2/16}<1/2$ for large $\beta$. This uses no fermion weight or spin structure in the box.

Partition the compact group $SU(2)$ into $M_\rho$ measurable bins of chord diameter at most $\delta=\rho/16$. Use all four forward links at every starting vertex having **at least one coordinate $0$ or $b-1$**. There are at most $32 b^3$ such marked links. Covering the just-proved probability $1/2$ by at most $M_\rho^{32b^3}$ joint bin choices, choose *one common tuple* for which
$$
 {\mathbb P}_{b,s}(\mathcal A_{\rho/2}\ \text{and the prescribed bins})
       \ge (2M_\rho^{32b^3})^{-1}.
$$
Fix one reference field belonging to this intersection. All restricted boxes below use its tuple and the same axis order. No pointwise conditional tail estimate is required.

Set $B=b\lfloor N/b\rfloor$ and tile $[0,B)^4$ by disjoint cubes with $b^4$ sites. Every positive directed link whose tail is in such a cube is assigned to that cube, including links leaving its last layer. Read these $4b^4$ coordinates as a periodic $b$-torus field. The boxes have independent product-Haar coordinates. On each require the joint event just described. For the remaining link tails in the complement define a map of site coordinates to the $b$-torus by taking $x\bmod b$ for $0\le x<B$ and zero for $B\le x<N$, separately in each coordinate. A positive unit step maps either to a positive step on the small torus or to a constant step. A step in a coordinate with $x<B$ advances, including $x=B-1$; when $x\ge B$ it collapses, including $x=N-1$ at the join if a leftover exists. Center each leftover link at the reference lift on its image edge, using $I$ for a collapsed step. Restrict it to the fundamental chord ball of radius $\delta$. Its Haar volume $v_\delta>0$ is independent of the center. All remaining variables have independent such restrictions.

A plaquette wholly internal to an individual cube which uses the identical four edges of its periodic box satisfies $\mathcal A_{\rho/2}$. For a plaquette straddling two cubes, each of its four link tails is in a first or last layer in at least one crossing coordinate, so its fundamental links have distance at most $\delta$ from the matching oriented reference links. For a plaquette meeting the complement, any tail in a cube lies on its boundary layer when the plaquette also has a vertex outside the tiled region. Tails in the complement already obey their ball restrictions. The pulled-back reference plaquette is an ordinary reference plaquette, or has identity holonomy when one or both directions collapse: opposite parallel steps in that direction have the same collapsed/advancing status, and the two transverse reference links agree when their separation collapses. Hence its physical chord is at most $\rho/2+4\delta<\rho$ by unitary telescoping, which also applies to reversed oriented links. Plaquettes wholly in the complement obey the same bound. These are statements about the fundamental gauge holonomies on the large torus across every periodic seam.

Let $k=(B/b)^4$ denote the number of full boxes. Compare the full action $E$ with the sum of their $k$ periodic Wilson actions on the assigned link coordinates. Only plaquettes rooted in the union of the last layers of the cubes or in the leftover region can change or be omitted. At most $C(V/b+bN^3)$ terms of defect in $[0,2]$ are involved. The full pure partition is consequently at most $e^{Cs(V/b+bN^3)} Z_{{\rm g},b}(s)^k$ by integrating all remaining independent Haar variables. On the restricted set its integral is at least
$$
 e^{-Cs(V/b+bN^3)}\, Z_{{\rm g},b}(s)^k
       (2M_\rho^{32b^3})^{-k}v_\delta^{4(V-B^4)}.
$$
Both comparisons allow arbitrary admissible $N$, with $V-B^4\le4bN^3$. Their ratio gives $-V^{-1}\log {\mathbb P}_{N,s}(\mathcal A_\rho)\le C_{\rho,C_0}(1+\beta)(b^{-1}+b/N)$. Since $N=e^{\beta/4}$ and $0<\kappa<1/8$, this proves (2), for example with $c_\rho=\kappa/2$.

## The physical absolute vacuum and active sites

Choose $\rho$ small enough, depending only on $d_0$, that $\mathcal A_\rho$ makes the site mask zero everywhere. This follows from its finite plaquette neighborhood and $1-(\operatorname{tr}U_p/2)^2\le\|I-U_p\|^2$. Throughout this event the full matrices in $p$ and $p_*$ coincide on the *large* torus with its original spin seam. In particular $|p|=|p_*|>0$ there by the regular gap. This step takes an absolute value without assigning a common physical orientation to the tiled event. The [local logarithm comparison, equation (1)](regular_reference_ward_moments.md) bounds $|\log |p_*|-\log p_m(I)|$ by $C_{d_0}(E+Ve^{-a_{d_0}N})$ on every field, where $p_m(I)>0$ is the flat physical Pfaffian. Thus, for large $N$,
$$
 \begin{aligned}
 Z_{\rm abs}&\ge p_m(I)e^{-C_{d_0}Ve^{-a_{d_0}N}}
          Z_{{\rm g},N}(\beta+C_{d_0})\,
                {\mathbb P}_{N,\beta+C_{d_0}}(\mathcal A_\rho),\\
 Z_*&\le p_m(I)e^{C_{d_0}Ve^{-a_{d_0}N}} Z_{{\rm g},N}(\beta-C_{d_0}).
 \end{aligned}
$$
Integrating $-\partial_s\log Z_{{\rm g},N}(s)=\mathbb E_{N,s}E\le C V/s$ over the fixed stiffness interval costs $C_{d_0}V/\beta$ in the logarithm. The pure mean-energy bound follows from the [two-stiffness pressure ratio][pure] and convexity, uniformly for $|s-\beta|\le C_{d_0}$. Combine this with (2) and the pointwise $|p|\le|p_*|$ from the [contraction on the active space](regular_reference_ward_moments.md) to get (1). The same lower bound holds for the absolute integral restricted to $\mathcal A_\rho$.

Let $S$ be the sites at positive weight in the curvature-only mask, and let $\nu_{\rm abs}$ and $\nu_*$ denote the respective normalized absolute probabilities. For every measurable set $D$, equation (1) gives $\nu_{\rm abs}(D)\le e^{C_{d_0}V/\beta}\nu_*(D)$. In [the regular-law tail, equation (2)](regular_reference_ward_moments.md) take rate $B+C_{d_0}$ to obtain for every fixed $B>0$ and some $K_{B,d_0}$,
$$
 \nu_{\rm abs}(|S|>K_{B,d_0}V\beta^{-2})\le e^{-BV/\beta}.
$$
Since $|S|\le V$, for each fixed $1\le q<\infty$ the $L^q(\nu_{\rm abs})$ norm of $|S|/V$ is at most $C_{d_0,q}\beta^{-2}$. This applies at the original negative endpoint. The signed partition comparison and the sign of the clover-inserted Ward numerator require their own estimates.

Independent OpenAI Codex AI review by the parent researcher checked the same-bin partition estimate, seams, collapsed-coordinate plaquettes and the absolute vacuum orientation. The [exact replay](check_admissible_absolute_pressure.py) checks the periodic and remainder interfaces using noncommuting fundamental links.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[norm]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21
[tilt]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md
[pure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/pure_su2_pressure_ratio.md
