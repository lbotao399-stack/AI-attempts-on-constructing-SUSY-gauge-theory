# A sharper kinetic comparison for the fixed-negative-mass pressure

OpenAI Codex, native-route reviewer for Li Botao. On the cubic torus and mass intervals of the [fixed-negative-mass proof](fixed_negative_mass_pressure.md), the oriented normalized pressure satisfies the stronger estimate

$$
 \left|N^{-4}\log(Z_m/Z_{\rm g})-N^{-3}\log\|F(I,m)\|\right|
       \le C\beta^{-1/5}+C/N.
$$

The original bound with exponent $1/15$, and its massive free local limits on each side of zero, follow at the stated scope.

**Exact link spectral order.** Use the convolution $K_\beta$ with decreasing eigenvalues $\lambda_d(\beta)=2e^{-\beta}I_d(\beta)/\beta$ for the integer representation dimensions $d=2j+1$. Decrease follows directly from the upper adjacent Bessel ratio in the [pressure calculation](physical_running_pressure.md). A fiber unitary $U$ with $|d'-d|\le D$ sends the space $d\le r-D$ into $d\le r$. Therefore

$$
 U^*1_{d\le r}U\ge1_{d\le r-D},\qquad
 U^*K_\beta U\ge\operatorname{diag}_{d}\lambda_{d+D}(\beta).
$$

The second inequality sums the first with positive weights $\lambda_r-\lambda_{r+1}$, using convergence of these bounded positive spectral sums. It holds on the entire link and fiber Hilbert space. Assume $D\ge1$ is an integer, $b=(1-\eta)\beta$ with $0<\eta\le1/2$, and $D\le c\eta\beta$ for a sufficiently small numerical $c$. Integrating the lower stiffness derivative bound (5) of the same calculation, with $x=d/\beta$ and $\Delta=\eta\beta$, gives

$$
 \log[\lambda_d(b)/\lambda_d(\beta)]
    \le C\eta-\Delta(\sqrt{1+x^2}-1).
$$

Summing $D$ adjacent inverse-ratio bounds at stiffness $\beta$ gives $\log[\lambda_d(\beta)/\lambda_{d+D}(\beta)]\le D[x+(D+2)/\beta]$, since $\operatorname{arsinh} u\le u$. On $0\le x\le1$, $\sqrt{1+x^2}-1\ge (\sqrt2-1)x^2$. The supremum of $Dx-(\sqrt2-1)\Delta x^2$ costs $C D^2/\Delta$. On $x\ge1$, $\sqrt{1+x^2}-1\ge(\sqrt2-1)x$, which absorbs $Dx$. It follows that

$$
 U^* K_\beta U\ge \exp[-C(\eta+D^2/(\eta\beta))]K_{(1-\eta)\beta}.
$$

For $D=0$ the unitary commutes with the convolution exactly. This argument also verifies the original wider-loss norm bound (3) on the growing parameters used there.

**Tree edge costs.** In each open spatial box choose its lower corner as root and use the actual ordered-coordinate path, first in direction one, then two, then three. For a tree edge $e$ write $D_e$ for four times the number of sites descending through it. The Fock spin of one site is at most two. Thus this bounds the change in $d$ of the controlled color rotation of its entire subtree, including inverse rotations and both creation/annihilation sectors. Sites below successive path edges receive successive noncommuting color rotations in root-path order. Each controlled unitary depends on its own link only. Conjugate the product convolution one edge at a time by that order; all the other link convolutions, including those already changed, commute with the unitary being applied. The resulting lower bound holds on the full Hilbert space and respects the transformed root Gauss representation. For boxes of side lengths between $l$ and $2l$, path lengths give

$$
 \sum_{e\;\mathrm{tree\ edges}}D_e\le C N^3 l,
 \qquad
 \sum_{e\;\mathrm{tree\ edges}}D_e^2\le C N^3 l^4 .
$$

Indeed a single box has at most $2l,(2l)^2,(2l)^3$ tree edges in the three respective directions, with subtree sizes bounded by $(2l)^3,(2l)^2,2l$. This gives $C l^7$ for its square sum and $C l^4$ for its first sum. Choose $\eta_e=\min(1/2,D_e/\sqrt\beta)$ on tree edges and leave the remaining bonds unchanged. With $l=\lfloor\beta^{1/5}\rfloor$ the maximum $D_e$ is $C\beta^{3/5}=o(\beta)$, so $D_e\le c\eta_e\beta$ for all tree edges eventually. Their aggregate logarithmic kinetic loss per spatial site is at most

$$
 C N^{-3}\sum_{e\;\mathrm{tree\ edges}}
       (D_e/\sqrt\beta+D_e^2/\beta)
     \le C(l/\sqrt\beta+l^4/\beta).
$$

**Spatial form and pure comparison.** I checked the single-link form interpolation (4): the original occupation matrix stays between $1+m$ and $7+m$ as each spatial adjoint shift is interpolated or cut. The mass intervals keep its inverse square root and its differentiated functional calculus bounded. The middle factor contributes its scalar logarithmic derivative and $d\Gamma$ of a trace-class derivative bounded by the trace norm of the finite-rank link change. The commuting left annihilation pairs contribute one such pair conjugated through the uniformly bounded occupation factors. Hence $\|C_F^{-1}\dot C_F\|\le C\|\dot U'_e\|$ independently of the Fock dimension, giving the two-sided relative form comparison. A flat open box permits an invariant maximizing vector: color identity in the one-particle matrices gives an invariant annihilation space, also on the zero-energy complement by identical choices in all three colors. Its one-dimensional vacuum transforms trivially under each root $SU(2)$. The product trial sector therefore contains the original pure gauge invariant space, including its time seam.

The pure lower integral after the kinetic comparison has bond-dependent temporal stiffness $(1-\eta_e)\beta$. Its entire compact **coordinate integrand**, including the positive spatial chord penalty, is at least the same integrand with all temporal stiffnesses set back to $\beta$, since each original plaquette defect is nonnegative. Thus the chord estimate uses the translation-invariant original pure law directly. The ordered tree bounds each internal link's mean chord by $C l/\sqrt\beta$, and deleting the boundary costs $C/l$ per site. The upper bound follows from the same form comparison and the actual positive norm-tilted gauge density, which also has mean spatial defect $C/\beta$. The spectral pressure estimate (6) used for the source consequences extends to any stated compact mass interval inside $(-1,\infty)$ by its original proof with the interval's constants in $e^{-CM}I\le F_m\le e^{CM}I$. These comparisons give a net error

$$
 C(l^{-1}+l/\sqrt\beta+l^4/\beta+N^{-1})
       \le C'(\beta^{-1/5}+N^{-1}).
$$

The bound is on the intensive signed vacuum pressure and the associated excitation-density comparison. It does not by itself locate a Ward zero on the physical refinement.
