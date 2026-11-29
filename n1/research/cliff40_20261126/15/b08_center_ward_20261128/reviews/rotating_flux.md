# Independent review of the rotating electric clover at a fixed probe

Human operator Li Botao. Independent AI reviewer OpenAI Codex, scope_review, 29 November 2026 in Los Angeles. Wilson–Majorana B08.3, issue 149. The coordinating author proposed using three phase-shifted electric clovers. I checked the ordered traces and the survival of a simple zero under nonuniform mass-independent observation weights.

Take $3\mid N$, $N\ge36$, $t=N/3$ and the full cap $|m|\le1/2592$. On top of the [periodic Cartan magnetic flux](../cartan_fields.md) in plane $12$, add homogeneous commuting phases to the three spatial links. Choose $k\equiv1\pmod3$ nearest $N/4$ (a tie would give $N=4k+6\equiv1\pmod3$), $w=2\pi k/N$ and $\varepsilon=2^{-24}N^{-3}$. With $j=0,1,2$ labelling the three spatial directions, take successive link-angle increments $\arcsin[\varepsilon\sin(w(s+jt))]$ at time $s$. Each full-period sum is zero by the oddness of the principal arcsine and time reflection modulo $N$; all three phase sequences may start at zero. The time-independent magnetic plaquette and its two seams are preserved by commutativity.

The four electric leaves give $e_j(s)=2\varepsilon\cos(w/2)\sin[w(s-1/2+jt)]$ on the third adjoint color. Thus at **each** point-probe time $s$ and separation $u$ the electric dot product is

$$
 \sum_{\substack{j=0,1,2\\\mathrm{spatial\ directions}}}e_j(s)e_j(s+u)=h_u,
 \qquad h_u=H\cos(wu),\qquad H=6\varepsilon^2\cos^2(w/2).
$$

The oscillating part of the sine product sums to zero over the three phases. Every clover selects the invariant color three and its spatially summed propagator is exactly the free thermal zero-spatial-momentum kernel. Distinct electric spatial labels give zero trace against either readout. A magnetic-electric term either has three or one distinct surviving spatial gamma matrices after contraction, giving zero against the identity or temporal gamma readout.

Write $a=1+m$, $g=G_+(t)$ and $f=G_-(t)$ as in the [two thermal image formulas](translated_flux.md). In particular $g>0$, $f<0$. The shift $t\mapsto t+1$ divides $g$ by $a$ and multiplies $f$ by $a$. Put $A=(h_{t+1}/a-a h_{t-1})/2$ and $B=(a h_{t+1}-h_{t-1}/a)/2$. The [unshifted electric spin trace and centered difference](cartan_fields.md) now give $\tau_1=-2gA+2fB$, $\tau_2=2gA+2fB$. With $b=2\sin(2\pi/N^2)$ the two magnetic $c$ values are $2b^2(g+f),2b^2(g-f)$; the electric ones are $2h_t(g+f),-2h_t(g-f)$, because the electric probe anticommutes with $\gamma_0$. The supercurrent row equals $-L c_{\rm magnetic}-\tau$, where $L=(a-a^{-1})/2$. The original ordered determinant and numerator at the orbit are therefore

$$
 D_B=8b^2(g^2A+f^2B),\qquad D_E=8h_t gf(A+B),
 \qquad D_*=D_B+D_E,\qquad P_*=L D_B .
$$

These are point-probe identities: all translates of the witness have the same full readouts even before any averaging, and gauge transforms preserve them. The two ordered products can therefore use different spacetime translates or gauges independently.

**Signs and derivative.** One has $5\pi/12\le w\le7\pi/12$, $h_t=-H/2$, and both $-h_{t+1}$ and $h_{t-1}$ lie between $H/2$ and $H$. Thus $A,B$ are strictly negative; $D_B$ and $D_E$ are both strictly negative. The ratio $R=D_E/D_B$ obeys $0<R\le H/b^2$, by $2|gf|\le g^2+f^2$ and $\max(-A,-B)/\min(-A,-B)\le2$. Both absolute logarithmic derivatives of $A,B$ are at most $1/a\le2$, since the terms in their negatives have the same sign. Each of $g$ and $|f|$ has absolute logarithmic derivative at most $4N$. Differentiating positive sums by their weighted logarithmic derivatives gives $|R'|\le20N R$. Hence the orbit ratio $M_*=L/(1+R)$ satisfies $|M_*'-L'|\le22NH/b^2$, with $H/b^2\le(6/64)2^{-48}N^{-2}$. In particular $2/3<M_*'<3$ and $M_*(0)=0$.

Set $E=|\log a|$. Either $g$ or $|f|$ is at least $e^{-Et}/(2\max(1,a))$. The estimates $b\ge8/N^2$, $H\ge2^{-48}N^{-6}$ and $\min(-A,-B)\ge H/2$ imply

$$
 |D_*|\ge |D_B|\ge2^{-48}N^{-10}e^{-2Et}.
$$

**Full conditioned law with observable-dependent exterior information.** Use the union of per-link chord balls of radius $r=2^{-400}N^{-40}$ around the complete gauge and spacetime translation orbit. This fixed open condition is mass-independent and has positive product Haar measure. The [static magnetic slice estimate](translated_flux.md) gives weighted inverse-block supremum $2^{12}N$ in the weight $e^{E\operatorname{dist}}$ and weighted row-sum norm $2^{12}N^2$. Every added angle has magnitude at most $2N\varepsilon$ by summing its increments. Each spatial direction combines orthogonal spin projectors; its two-hop norm changes by at most $4N\varepsilon$. The full rotating perturbation is diagonal in time and has norm at most $12N\varepsilon$, with $2^{12}N^2(12N\varepsilon)<1/2$. Thus the witness weighted inverse block supremum is at most $2^{13}N$. The static minimum singular value is at least $2/N$ and these rotations preserve a smallest singular value greater than $1/N$; continuous turning on of all phases preserves the positive Pfaffian. Throughout the tube the unweighted inverse norm is at most $2N$ and the Pfaffian remains positive.

The additional tube perturbation has weighted row norm at most $32r$. A second resolvent series gives full weighted inverse block supremum at most $2^{14}N$ and block difference from the corresponding witness at most $2^{32}N^3r$. The weighted block supremum of the squared inverse is at most $2^{28}N^3$ and its difference at most $2^{47}N^5r$. For each reduced full row $X$ keep the actual point source: its norm is at most $12$, and the summed sink has norm at most $12N^{3/2}$. Each endpoint changes by at most $48r$ times its respective spatial factor. The centered time shift costs at most $e^E<2$ and the spin trace at most four. Including $\partial_mD^{-1}=-D^{-2}$ gives

$$
 \begin{aligned}
 |X|,|X_*|&\le2^{26}N^{5/2}e^{-Et},&
 |X-X_*|&\le2^{46}N^{9/2}r e^{-Et},\\
 |X'|,|X_*'|&\le2^{40}N^{9/2}e^{-Et},&
 |X'-X_*'|&\le2^{61}N^{13/2}r e^{-Et}.
 \end{aligned}
$$

Take any nonnegative mass-independent weight on pairs in this tube that has positive finite original integral; no uniform bound on its contrast is required. Use brackets for its normalized two-history average with the original Wilson weights and both *actual* positive Pfaffians. For $K=P,D$ use the ordered reduced two-history polynomial in the full rows, or its symmetrization. The pointwise difference from its constant orbit value is at most $2^{74}N^7 r e^{-2Et}$. Replacing one differentiated factor gives the derivative difference at most $2^{90}N^9 r e^{-2Et}$. In differentiating the normalized average there is also the covariance with the sum of the two Pfaffian log derivatives, bounded by $24N^5$ in absolute value. Subtract the constant orbit value inside this covariance. The resulting estimates are

$$
 |\langle K\rangle-K_*|\le2^{74}N^7r e^{-2Et},\qquad
 |\langle K\rangle'-K_*'|\le2^{92}N^{12}r e^{-2Et}.
$$

All constants are independent of the chosen weight. Consequently $\langle D\rangle<0$, $|\langle D\rangle|\ge2^{-49}N^{-10}e^{-2Et}$ and $|\langle D\rangle'|\le2^{71}N^7e^{-2Et}$. Applying the quotient rule to $\langle P\rangle-M_*\langle D\rangle$ gives

$$
 \left|\frac{\langle P\rangle}{\langle D\rangle}-M_*\right|
 \le2^{124}N^{17}r,\qquad
 \left|\partial_m\frac{\langle P\rangle}{\langle D\rangle}-M_*'\right|
 \le2^{245}N^{34}r .
$$

The ratio is strictly increasing with derivative above $1/2$ and has opposite signs at the prescribed endpoints. Its unique simple zero has $|m_{\rm root}|\le2^{-275}N^{-23}$. Product weights give the original products of complete separately integrated readouts; a non-product weight gives the corresponding joint average of the two-history kernel. For actual mass-independent October gauge-output likelihoods on the two histories the preceding result applies with their product. Every fixed finite lawful history has positive output likelihood at every input through the normalized compact gauge noises, so restriction to the tube has positive normalization. The proof does not control contributions from the complement of the tube in the unrestricted Wilson law or unrestricted coarse conditional law. Additional Map 1.5.0 credit is zero.
