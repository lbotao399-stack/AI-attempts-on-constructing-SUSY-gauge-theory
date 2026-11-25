# A positive total-action threshold for a negative Wilson Pfaffian

Let $S_W=4\sum_p(1-\operatorname{tr}_{\mathbf 2}U_p/2)$ be the original total fundamental action before division by $g^2$. There are universal $s_0,C>0$ such that on the cubic thermal torus, for $0<\delta\le1/2$, $N\delta\ge C$,

$$
 S_W<s_0\quad\Longrightarrow\quad
   \operatorname{Pf}(CD_{-\delta})>0,\qquad
   s_{\min}(D_{-\delta})\ge\delta/2.                              \tag{1}
$$

A physical pin with norm $o(\delta)$ preserves the sign and has smallest singular amplitude at least $\delta/2-o(\delta)$. This criterion uses the total action and the original orientation. It does not require a choice of a global gauge for the links.

**Signature at regulator mass minus one.** Denote by $H=\gamma_5 D_{-1}$ the Hermitian regulator, by $W$ the covariant Wilson half-Laplacian, and by $S_i=(T_i-T_i^*)/2$ its antisymmetric shifts, with the original adjoint transports and thermal signs. Write

$$
 H^2=L+E,\quad L=(W-I)^2-\sum_{i\;\mathrm{axes}} S_i^2,
 \quad E=-\sum_{i<j\;\mathrm{axes}}\gamma_i\gamma_j[S_i,S_j]
          +\sum_{j\;\mathrm{axes}}\gamma_j[W,S_j].
$$

The scalar $L$ acts identically on spin. The commutators are finite sums of two-step paths differing by an elementary plaquette. Their fieldwise operator norm is at most $C\max_p\|1-\operatorname{Ad}U_p\|$, and their squared Hilbert–Schmidt norm at most $C\sum_p\|1-\operatorname{Ad}U_p\|^2\le C S_W$, since each face appears only a bounded number of times. The right side of the [local Wilson-square derivation](../mass_root/wilson_curvature_singular_rank.md) before restricting its mass parameter is $H_r^2\ge 2(1-r)W+r^2I-V$, where $H_r=\gamma_5D_{-r}$ and $V(x)$ is the fixed finite sum of nearby adjoint face chords times its numerical constant. All positive scalar remainders in the derivation are independent of $r$; thus the identity bounds the quadratic form also for $1/2\le r\le1$. At $r=1$ the kinetic coefficient is zero. Since $\|V\|_\infty+\|E\|\le C\sqrt{S_W}$, both $H^2,L$ are bounded below by $I/2$ for a sufficiently small universal threshold, and $\|H\|\le C$.

Use $\operatorname{sign}H=\pi^{-1}\int_0^\infty t^{-1/2}H(H^2+t)^{-1}\,dt$. With $R=(L+t)^{-1}$ the first two terms of the exact resolvent expansion are $R-RER$. Their traces after multiplication by $H$ vanish individually. Indeed $H$ has spin factor $\gamma_5$ times Clifford degree zero or one, $E$ has degree at most two, and $R$ is spin scalar. Every spin trace of $\gamma_5$ times at most three Euclidean Clifford matrices is zero. The exact remaining term is $RER E(H^2+t)^{-1}$. Its trace times $H$ is bounded by $C\|E\|_{\rm HS}^2(1+t)^{-3}$ by Schatten Hölder. The integral converges and therefore

$$
  |\operatorname{Tr}\operatorname{sign}H|\le C\|E\|_{\rm HS}^2\le CS_W .
$$

This signature is an integer. Shrink $s_0$ so it is zero. At positive bare mass the original Pfaffian is positive by accretivity and mass continuation, and its Hermitian signature is zero by continuation to large positive mass. For the real adjoint links Kramers multiplicity means half the change of negative inertia determines the relative Pfaffian sign. Consequently $D_{-1}$ has its original positive orientation on every such field. This step handles all flat holonomies and avoids an assumption about the topology of an interpolation.

**Propagation to the prescribed mass.** One has $\|V\|_{\ell^2(\rm sites)}\le C\sqrt{S_W}$ by the same face count. On the four-dimensional periodic lattice the scalar Sobolev inequality in counting norms gives $\|f\|_4^2\le C[\sum_{x,i}|f(x+e_i)-f(x)|^2+N^{-2}\|f\|_2^2]$. For example extend nonnegative site values by multilinear interpolation on each unit cube. Its fourth power integral bounds the counting fourth norm below by a fixed constant, since all vertex weights are nonnegative and have a fixed fourth-power integral; its gradient square is bounded by the counting edge energy. The ordinary Sobolev inequality on the unit torus and rescaling give the stated $N^{-2}$ coefficient. Apply this to the periodic scalar $f(x)=|v(x)|$ of a spin-color vector. Its ordinary edge gradient is bounded by the covariant edge gradient by the triangle inequality, including the thermal sign. Thus

$$
 \langle v,Vv\rangle\le C\sqrt{S_W}\big(\langle v,Wv\rangle+N^{-2}\|v\|^2\big).
$$

For $\delta\le r\le1/2$, the local square gives $H_r^2\ge r^2I-C\sqrt{S_W}N^{-2}I$ once $s_0$ is small, retaining a nonnegative kinetic term. At $N\delta\ge C$ this is at least $r^2I/4$. For $1/2\le r\le1$, the crude bound $H_r^2\ge r^2I-\|V\|_\infty I$ also stays positive. Continuous variation from $r=1$ therefore transfers the positive sign to $r=\delta$ and proves (1).

**Exact cold rate at each finite prescribed mass.** Let $I_N^-(\delta)=\inf\{S_W(U):\operatorname{Pf}(CD_{-\delta}(U))<0\}$ with value $+\infty$ for an empty set. The local [BPST spectral-flow construction](critical_mass_bpst_spectral_flow.md), when applied to $\delta\to0$ and $N\delta\to\infty$, gives

$$
    0<s_0\le\liminf_N I_N^-(\delta)\le\limsup_N I_N^-(\delta)\le8\pi^2 .
$$

For the actual unpinned integrated thermal partition at fixed $N,\delta$ in this range, put the Boltzmann factor $e^{-S_W/u}$ with $u>0$, keeping the chosen $\delta$ fixed while the coupling varies. Denote by $Z_-,Z_+$ the absolute integrals on the two strict sign regions. The negative set is open and its absolutely weighted Haar measure is positive on each nonempty smaller open subset, so compactness and Laplace upper and lower bounds give $\lim_{u\downarrow0}u\log Z_-=-I_N^-(\delta)$. A flat field with positive thermal Pfaffian has $S_W=0$, and (1) gives a strict gap to the negative set, so $\lim_{u\downarrow0}u\log(Z_+-Z_-)=0$. In particular

$$
 \lim_{u\downarrow0}u\log\left(\frac{Z_{\rm abs}(u,-\delta)}{Z(u,-\delta)}-1\right)=-I_N^-(\delta).
$$

Here the exact numerator of the correction is $2Z_-$, and the original signed denominator is $Z_+-Z_-$. This ordered zero-coupling limit has no uniform finite-volume prefactor in the proof. The total-action threshold therefore leaves the actual sign ratio on simultaneous logarithmic refinement open.
