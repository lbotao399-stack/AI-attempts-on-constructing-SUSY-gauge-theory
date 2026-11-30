# Physical odd-sector energy below the one-loop Wilson coefficient

Issue #149, Wilson–Majorana B08/C14. Li Botao, human operator. OpenAI Codex, derivation. Inputs `2d8fdb9cc98ee492e7ab9406fa3dd841edc316a6` and the [signed mesobox estimate, equations (2)–(5)][marked]. Write $b_{\rm pole}=4c_W$ for the [one-loop displacement in stiffness units](one_loop_mass.md). Keep $\beta=4\log N/K$, $K>0$, and a tiling by cubes of side $\sqrt\beta\le L\le2\sqrt\beta$ with $N/L$ an even integer. The gauge field is periodic, the physical gluino periodic in space and antiperiodic in time. For $0\le b<b_{\rm pole}$ and $-b/\beta\le m\le0$, the largest transfer eigenvalues $\Lambda_+,\Lambda_-$ in the even and odd physical sectors satisfy
$$
 \liminf_N\big[\beta\log(\Lambda_+/\Lambda_-)-\beta m\big]\ge b_{\rm pole}.                 \tag{1}
$$
In particular at $m=-12/(25\beta)$ the lower limit of $\beta\log(\Lambda_+/\Lambda_-)$ is strictly greater than $21257112/10^7$ on these refinements. The [angular result](signed_winding.md) still covers other periods under its own hypotheses.

On the cubic torus the absolute integral of a unit single-site two-gluino coefficient in seam parity $A$, divided by the signed vacuum, is bounded by $C_c\exp[-c d_A(r)/\beta]$ for every $0<c<b_{\rm pole}-b$. Here $d_A(r)$ is the shortest Euclidean image length in the [specified winding parities](euclidean_winding.md#resolving-all-four-winding-parities). The unmarked component has $r=0$. Bounded gauge spectators, in particular any bounded readout of the normalized October history, may be retained. Summing the original six clover rows at $t=N/3$ costs a polynomial prefactor. Their upper log rate at speed $N/\beta$ is at most $-(b_{\rm pole}-b)/3$. For the odd closure on the long arc it is at most $-2(b_{\rm pole}-b)/3$. These are absolute estimates on signed coefficients, including at physical Pfaffian zeros.

## The lifted Wilson form under a real tilt

Fix a strict lower coefficient $b_1<b_{\rm pole}$ above $b$. Use the mesobox mark for $W+\lambda D_0^*D_0$ as in [the pinned estimate][marked], with $\lambda$ chosen for $b_1$. Here $W=\operatorname{Re}D_0$ includes arbitrary unitary seam phases. Internal box coercivity is unchanged by moving these phases to the boundary. Let $P$ project onto all marked sites. Use exactly the positive lifted bare matrix $D_m+H$ of that estimate, with $H=hP$ and $h=(c_1/\beta)/(1+\lambda c_1/\beta)$, $c_1/4>b_1$. Let $B$ denote this matrix after distributing real logarithms on bonds, of modulus at most $\alpha v_\mu$ on axis $\mu$, with nonnegative axial budgets of squared sum one. For uniform control of the mass term choose $\alpha=m+c_*/\beta$ with $b<c_*<b_1$. Then $\alpha>0$. The [Wilson bond estimate](euclidean_winding.md#a-bond-identity-for-the-wilson-tilt) yields
$$
 \operatorname{Re} B\ge e^{-\alpha} W+(m-e^\alpha+1)I+hP,\qquad
 \|B-D_0\|\le C/\beta .
$$
By $\|x+y\|^2\ge(1-\beta^{-1/2})\|x\|^2-(\sqrt\beta-1)\|y\|^2$, the form $\operatorname{Re}B+\lambda B^*B$ therefore retains $1-O(\beta^{-1/2})$ times $W+\lambda D_0^*D_0$, with additional scalar error $O(\beta^{-3/2})$. Retain a sufficiently small fixed part $\theta W$. On the unmarked sites the remaining box form dominates $(1-\theta-O(\beta^{-1/2}))b_1/\beta$, and on the marked sites $h$ exceeds this floor. Since $m-e^\alpha+1=-c_*/\beta+O(\beta^{-2})$, for some $\eta>0$ and all sufficiently large cutoffs,
$$
 \operatorname{Re} B+\lambda B^*B\ge Q,\qquad Q=\theta W+(\eta/\beta)I .                   \tag{2}
$$
The same estimates hold for smaller tilt budgets. They also hold on the long temporal rectangles below.

For $R=I+\lambda B$ one has $R^*QR\le C Q$. Indeed $D_0$ is a finite sum of projected covariant first differences, each bounded on a vector by a constant times $\langle W\rangle^{1/2}$ from the sum of squared edge differences. Hence $\|Bv\|\le C\|Q^{1/2}v\|$. Since $Q$ is uniformly bounded, the claimed inequality follows by the triangle inequality. For every $v$, (2) now gives
$$
 \|Q^{1/2}v\|^2\le\operatorname{Re}\langle Rv,Bv\rangle
 \le C\|Q^{1/2}v\|\,\|Q^{-1/2}Bv\|,\qquad
 \|Q^{1/2}B^{-1}Q^{1/2}\|\le C .                                         \tag{3}
$$
This gives a bounded Gram cost per single-site row by the covariant heat estimate in [the source-minor proof](signed_temporal_decay.md#positive-comparison-on-the-fine-lattice). On $N^3\times n$, $n\ge N$, scalar heat domination gives the same bound by the scalar walk on the $N^4$ torus when $n$ is a multiple of $N$ (every closed rectangular walk projects to a closed cubic walk). A general unit row costs at most $C\sqrt\beta$.

## The volume of the marks under the lifted density

Let $v$ now denote the total number of marked sites, $M$ the number of tiling boxes, and $q=e^{-c'L^4}$ from [the chessboard inequality (4)][marked]. Under the positive lifted all-antiperiodic probability $\nu$, for any specified set $S$ of boxes,
$$
 \nu(S\text{ all marked})\le
 \frac{q^{|S|}(1+2q)^{M-|S|}}{1-[(1+2q)^M-1]}.
$$
Indeed each forced box contributes exactly $Y_1$ and the remaining factors expand as $1+Y_1-Y_0$. For every fixed $D>0$ expand the exponential moment as a product of $1+(e^{DhL^4}-1)1_{\rm mark}$. Since $hL^4=O(\beta)$ while $-\log q$ has order $L^4\ge\beta^2$, one obtains $\int e^{Dh v}\,d\nu=1+o(1)$ whenever $M\le N^9$. Going to other real spin seams multiplies the positive lifted density by $1+o(1)$ uniformly. This follows from (3) and the determinant comparison below at zero internal restoration parameter. The prefactor $\det(I+\lambda c_1P/\beta)^{1/2}$ in the pinned lifted density is seam independent and at least one.

On the long rectangle $n=N^6$ the required chessboard input follows directly from the cubic one. Cut into $n/N$ temporal slabs of length $N$ and reconnect the last time link of each slab to its own first slice, retaining its link variable and imposing an antiperiodic spin seam on each new closure. All internal mesobox marks agree. For $V=N^3n$ the $O(V/N)$ reconnected plaquettes change the Wilson weight by at most $e^{C\beta V/N}$. The Grassmann action changes by $O(V/N)$ elementary bilinears of uniformly bounded coefficient and row norms: expand each spin/color hopping matrix into its bounded number of entries. Each bilinear squares to zero, so its exponential is a linear factor. On the all-mark event, every ordered product of $2j$ rows on a cubic slab at mass $m$ is bounded in absolute value by $(C\beta)^j$ times the positive lift at that field by [the comass estimate (3)][marked]. An odd slab integral vanishes. At $m+h$ the same bound holds against its own positive Pfaffian by $\operatorname{Re}(D_m+h)\ge(m+h)I$ and the exterior-power bound on complementary Pfaffians. Including the $Y_1$ scalar where prescribed, both comparisons are bounded by the all-mark lifted integrand. Each slab's all-mark lifted integral is bounded by $q^{N^4/L^4} Z_{m,{\rm A}}(N)$ by (4) with $Y_1$ everywhere. Expanding all seam factors thus bounds either fully disseminated rectangular numerator by
$$
 e^{-c'V+C(\beta+\log(1+\beta))V/N}\, Z_{m,{\rm A}}(N)^{n/N}.
$$
For the positive transfer $T$ with the spatial antiperiodic signs, $Z_{m,{\rm A}}(j)=\operatorname{Tr}T^j$ with a common per-step normalization. Hence $Z_{m,{\rm A}}(N)^{n/N}/Z_{m,{\rm A}}(n)\le(\operatorname{Tr}T/\|T\|)^{n/N}$. The [one-step bound](../reviews/positive_endpoint_quantitative_window.md#upper-rate-for-the-true-evenodd-ground-energy-difference) has log cost $C(1+\beta)N^3$ for this ratio before the power $n/N$. Spatial sign shifts preserve the bounds on the canonical fermion block and the singlet trial. The total added cost is $o(V)$. [Four-axis reflection on rectangular even tilings][reflection] now proves (4) for this rectangle, possibly with smaller $c'$. This proves the asserted mark moment and the same signed-vacuum comparison as (5) there.

## Spin closures and the parity projection

Distribute the complex seam moduli as in the [cubic Euclidean winding proof](euclidean_winding.md) or the [one temporal seam proof](signed_winding.md). Equation (3) prevents zeros of $\det B$ throughout the complex twist tube. On the unit torus $\gamma_5$-Hermiticity makes the determinant real, and it is positive at the physical reference by the lifted comparison. Connectedness fixes its sign. Its holomorphic logarithm is single valued since the unit circles generate the periods of the tube. The bounds on its nonconstant Laurent coefficients follow from the same seam derivative trace estimate, using $\|B^{-1}\|\le C\beta$. On the cubic torus the derivative price is $CN^3\beta$. On the rectangle varying only the temporal seam gives the same price; for comparisons between spatial closures there the transverse area is at most $N^2n$, still a polynomial. Shrink the tilt radius by $\varepsilon/\beta$ with $0<\varepsilon<c_*-b$. Summing the nonzero Laurent modes makes the normalized lifted determinant bounded on the smaller tube.

Remove the lift by replacing $B$ by $B-zhP$ inside every marked Dirac determinant. Multilinear expansion and (3) bound the internal price by $(1+C|z|h)^{12v}$, uniformly on every fixed disk in the complex parameter $z$. Incorporating a site row has bounded cost in (3). The [minimum-modulus division at real closures](signed_winding.md#division-at-the-two-real-majorana-closures) and the [sixteen-seam convolution on cubes](euclidean_winding.md#resolving-all-four-winding-parities) use only these estimates and a positive lifted Pfaffian at the reference. They retain $e^{C(1+hv)}$ and the relevant winding exponent at the physical value $z=1$. Integrating this factor is precisely the mark moment above. Normalization by the original signed vacuum is valid because the original and lifted integrands agree off the marks and the undivided vacuum is dominated by the lift everywhere. Taking $c_*\uparrow b_1$, $\varepsilon\downarrow0$ and $b_1\uparrow b_{\rm pole}$ proves the cubic claim.

On $N^3\times N^6$ use only the temporal half-difference, keeping the spatial closures physical. The odd thermal probability is bounded by $C\exp[-n(m+(c_*-\varepsilon)/\beta)]$. The positive even and odd trace comparison in [the transfer estimate](signed_winding.md#thermal-parity-and-energy) costs at most $C(1+\beta)N^3/n$ in fine-lattice energy. This error times $\beta$ vanishes. The same three strict-margin limits prove (1). At a fixed physical spatial side the odd excitation energies therefore diverge on this strip. A physical-separation Ward numerator can have either sign under an absolute upper bound. The unrestricted numerator sign at $N/3$ and the admissibility of a mass root still require a relative comparison.

[marked]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md
[reflection]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_all_ap_reflection.md

## Changing the spatial spin structure of the physical vacuum

Let $T_s$ be the positive transfer operator on the spatial torus with one of its eight spatial spin structures $s$. Use the same transfer normalization for each. Uniformly on the same strict mass strip there is $\kappa>0$ such that
$$
 \max_{s,s'}\left|\log\|T_s\|-\log\|T_{s'}\|\right|\le e^{-\kappa\beta^2}
$$
at every sufficiently large compatible cutoff. The vacuum belongs to even parity for all eight by the preceding temporal winding proof with the corresponding fixed spatial signs. At fixed physical box size, multiplication by the inverse lattice spacing preserves decay faster than every inverse power of $N$.

Indeed take $n=N\lceil e^{k\beta^2}/N\rceil$ with $0<k<c'$ smaller than the rectangular chessboard exponent after the slab comparison. Its cost per site is independent of $n/N$. Now $\log M\le k\beta^2+O(\beta)$, and $M q e^{DhL^4}=o(1)$ for every fixed $D$. In the one-spatial-seam logarithmic derivative use transverse area $N^2 n$. Its logarithm is $O(\beta^2)=o(N/\beta)$. Consequently the positive lifted determinants have ratio $1+o(1)$ uniformly across all eight seams, by the same Laurent bound. The same holds for the integrated signed vacua by the preceding exceptional-set estimate. For $Z_s(n)=\operatorname{Tr} T_s^n$,
$$
 0\le\log Z_s(n)-n\log\|T_s\|
 \le\log(\operatorname{Tr}T_s/\|T_s\|)\le C(1+\beta)N^3.
$$
Dividing the difference by $n$ gives the claim with any fixed $0<\kappa<k$.

At fixed positive $m$, every field has a positive oriented Pfaffian for either spatial seam at all thermal periods. In the expansion into hops along a changed spatial axis, the inverse of its diagonal block has norm at most $q_m=(1+m)^{-1}$. A closed word distinguishing the two signs has length at least $N$. The half log-determinant series for their difference is bounded in absolute value by $12nN^3\sum_{j\ge N}q_m^j/j\le 12nN^2 q_m^N/(1-q_m)$ on every field. Pointwise comparison of the positive weights and $n\to\infty$ therefore give, with $d_H(s,s')$ the number of spatial signs that differ,
$$
 |\log\|T_s\|-\log\|T_{s'}\||\le
 \frac{12 d_H(s,s')N^2}{1-q_m}\,q_m^N .
$$

[Independent lifted-form, slab and spin-structure review](../reviews/subpole_winding_scope.md)
