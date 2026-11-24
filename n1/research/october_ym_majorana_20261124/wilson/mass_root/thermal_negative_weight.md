# Eighth-order suppression of the negative Wilson Pfaffian at fixed thermal volume

On the fixed four-torus of the [thermal center law](thermal_center_limit.md), let $Z_m$ and $Z_{\rm abs}$ be the original signed and absolute Wilson–Majorana partitions. For sufficiently small $g>0$ and all $-1\le m\le1$,
$$
 0\le\frac{Z_{\rm abs}}{Z_m}-1
 \le \frac{C_V g^7\min\{g,|m|\}}{\log(1/g)}.                     \tag{1}
$$
For any compact subinterval of $[-1,1]$ avoiding zero the bound improves to $C_V e^{-c_V/g^2}$, with constants also depending on the subinterval. Every arbitrarily rough configuration remains in the physical integrals. Constants in this theorem can depend on the fixed volume.

At any flat field $D_W(m)$ has nonzero scalar Pfaffian except at $m=0$ on the exceptional flats described in [the original short-path probe](unpinned_local_mass.md). There are exactly eight null spin-color coordinates there. At a flat the neighboring masses give the positive factor $m^4$ times an oriented positive complement; the sign at every invertible flat is positive by continuation from $m>0$. This description holds for the full interval $[-1,1]$, since a zero-sine momentum with a component of $\pi$ costs at least two in the Wilson mass. Compactness shows that negative Pfaffians at sufficiently small gauge action can occur only in an arbitrarily small fixed neighborhood of the exceptional fields and $m=0$. For fixed mass bounded away from zero, the negative sector thus has a fixed strictly positive gauge-action cost. The strictly positive finite-volume lower bound for $Z_m/Z_{\rm gauge}$ in the center law gives the exponential assertion.

In tree gauge the exceptional flats sit on smooth six-dimensional patches with coordinates the two common-axis variables and the four signed Cartan holonomy angles; the time holonomy there is noncentral. Write $y$ for the $d=9V-3$ independent real normal coordinates and $\bar U$ for the flat projection in such a patch. The normal form proved in the short-path calculation gives $S_W(U)\ge c_V |y|^2$ and a bounded Haar Jacobian. Make the patches small enough that all Wilson matrices along the normal segment from $\bar U$ to $U$ differ from $D_W(\bar U,m)$ by at most $C_V|y|$ in operator norm. If $P_m(U)<0$, nonnegativity of $P_m(\bar U)$ and continuity along this segment imply that $D_W(\bar U,m)$ has at least one singular value at most $C_V|y|$.

The exactly free Cartan-neutral modes on these flats have a positive uniform thermal singular gap at this fixed volume over $[-1,1]$. The small flat singular value must consequently belong to a charged joint phase vector $k$. It has multiplicity at least eight: the free spin symbol has all four singular values equal, and charge conjugation sends $k$ to $-k$ in the other charged color, including the same thermal seam. Each $|\sin k_\mu|\le C_V|y|$, and each small phase is near zero modulo $2\pi$. Indeed any component near $\pi$ gives a real Wilson part at least $2-C_V|y|^2+m>1/2$ for a small enough patch. Multiplying the phase by its period then shows that all four Cartan holonomy angles are within $C_V|y|$ of the exceptional values: in the three spatial directions they are $0$ or $\pi$, while in time they are $\pi/2$ modulo $\pi$ because of the spin sign. At fixed $y$ this restricts four independent tangential angles to volume at most $C_V|y|^4$. The common axis has bounded patch area. No choice of gauge or of the small charged momentum is made in the original weighting.

Singular-value Lipschitz continuity transfers the same eight small values with bound $C_V|y|$ to the actual $D_W(U,m)$. A complex skew matrix in unitary congruence form has repeated pairs of singular values, and the normalized Pfaffian modulus is the product of one amplitude from each pair. In addition, when $P_m(U)<0$, there is a Pfaffian zero for this very $U$ at some mass between $m$ and zero, since $P_0(U)\ge0$ by positive-mass continuation. At least one pair at $m$ is therefore at most $|m|$. All other singular values stay uniformly bounded on the compact set. It follows that
$$
     |P_m(U)|\le C_V |y|^3\min\{|y|,|m|\}
      \qquad(P_m(U)<0)
$$
in these patches. Away from them use $C_V\min\{1,|m|\}$ at any negative configuration by the same mass crossing. The whole remaining negative set has a fixed positive gauge energy.

Thus the original negative absolute mass is bounded above by
$$
 C_V\int_{\mathbb R^d}
  e^{-c_V|y|^2/g^2}|y|^7\min\{|y|,|m|\}\,dy
       +C_V\min\{1,|m|\}e^{-c'_V/g^2}
 \le C'_V g^{d+7}\min\{g,|m|\}.
$$
The original signed vacuum satisfies $Z_m\ge c_Vg^d\log(1/g)$ on this interval by the center theorem. Since $Z_{\rm abs}-Z_m$ is twice the negative absolute mass, (1) follows.

With $2k$ unit original fine rows and their full alternating unnormalized tensor norm $F_k$, its value is the product of the $6V-k$ largest singular pair amplitudes. On the negative sector at least $\max(4-k,0)$ surviving factors cost $C_V|y|$. The same angular integration therefore gives the uniform bound
$$
 \frac{\int_{P_m<0} e^{-S_W/g^2}F_k\,dU}{Z_m}
   \le \frac{C_{V,k}\,g^{4+\max(4-k,0)}}{\log(1/g)}.
$$
This estimates the complete unnormalized source tensor on the negative sector even for gauge-dependent bounded choices of its fine rows. It resolves a fixed-volume rate and does not control constants on physical refinement.
