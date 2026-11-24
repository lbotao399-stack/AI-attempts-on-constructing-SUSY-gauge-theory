# Fine Wilson energy with the physical Pfaffian at arbitrary depth

Set the final Majorana field and original sources to zero, and integrate all final coarse gauge links in the [actual repeated compact block](../intrinsic/iterated_cycle_body.md). At any depth $j\ge1$ the fine fermion matrix in the normalized scalar law is $D_W(m)+2Q_{(j)}^\dagger Q_{(j)}/(3^j-1)$. At $m\ge0$ its charge-normalized Pfaffian is nonnegative, and its norm is at most $m+9$. Keep all the positive normalized transition kernels at their original stiffnesses. Let $E=\sum_p(1-\operatorname{tr}_{\bf2}U_p/2)$ and $V$ be the number of fine sites. The following bound is independent of the number and parameters of these kernels.

## Trial fields with a fine covariant gap

Put $u=1/[2(1+\beta)^{1/4}]$ and $c=\sqrt{1-u^2}$. In the three spatial directions choose constant fundamental quaternions with real part $c$ and imaginary parts $u$ times the three respective coordinate units; use identity in the time direction. In a quaternion representation with the right-handed cross product, the oriented fundamental plaquettes in planes $12$ and $23$ have the same real part and the following imaginary parts:
$$
 1-2u^4,qquad
 (k,-k,l),\quad(l,k,-k),\qquad k=2cu^3,\quad l=2c^2u^2 .
$$
A choice of conjugate matrix conventions gives the same lengths and angle. Each imaginary part has squared length $4u^4(1-u^4)$; the absolute scalar product of their unit axes is $u^2/(1+u^2)$. For a unit quaternion of imaginary part $v$ and axis $n$, the squared adjoint displacement of a vector $x$ is $4|v|^2(|x|^2-|n\cdot x|^2)$. The largest eigenvalue of the sum of the two axis projections is one plus their absolute scalar product. Consequently the sum of the two squared adjoint displacements is at least $16u^4(1-u^2)|x|^2\ge12u^4|x|^2$.

Restrict each of the $4V$ fine links to the chord ball of radius $r=u^2/64$ about its indicated constant. A four-link plaquette differs from its reference by at most $4r$ and its adjoint operator by at most $8r$. In the direct sum of two plaquette outputs the perturbation of the displacement operator is at most $8\sqrt2 r$. Since $\sqrt{12}-\sqrt2/8>3$, every site of every such field satisfies
$$
 \sum_{p=12,23}\|(\operatorname{Ad} U_p-I)x\|^2\ge9u^4\|x\|^2 .
$$
This holds for a complex spin-color field by tensoring the real color inequality with the spin identity. On the torus every elementary plaquette contains its four spin boundary signs with product one. Telescoping its transported spinor around the ordered path gives the squared displacement bounded by four times its four squared covariant link differences. On summing over both plaquettes based at every site the largest multiplicity of a positive fine edge is four (direction two). Hence
$$
 9u^4\|\psi\|^2\le16\sum_{e\;{\rm fine\ edges}}
 \|T_e\psi_{\rm end}-\psi_{\rm start}\|^2
 =32\operatorname{Re}(\psi,D_W(0)\psi).
$$
This gap is present before any blocking. Every positive row lift preserves it, regardless of the intermediate compact fields.

## Entropy and incoming alignment

All trial reference plaquette chords are at most $2u^2$. Thus the perturbed Wilson energy obeys
$$
 E\le3V(2u^2+4r)^2
  =\frac{3267}{256}Vu^4\le13Vu^4,\qquad \beta E\le13V/16 .
$$
The trial Haar volume is $H(r)^{4V}$ with $r=1/[256\sqrt{1+\beta}]$; $H$ is the [exact Haar ball function](physical_alignment.md). On this entire set the actual Pfaffian is at least $(m+9/[512(1+\beta)])^{6V}$. The original normalized compact transition kernels have unit total integral over *every* history for each fixed initial fine field before inserting this lower bound, with the same unit integral when bounding the Pfaffian from above by $(m+9)^{6V}$. The field-independent fermion contact cancels from the ratio. At unchanged gauge-kernel stiffnesses and $m\ge0$, for every compatible $V,j$ this gives
$$
 \frac1V\log\frac{Z_{\beta/2}}{Z_{\beta}}
 \le \frac{13}{16}+6\log[512(1+\beta)]-4\log H(r)
 \le \frac{13}{16}+6\log512+4\log(3\pi)+12\log256+12\log(1+\beta).
$$
Twice this expression divided by $\beta$ bounds $\mathbb E_\beta E/V$. The same argument as (2) of the [two-step estimate](physical_alignment.md) gives its full-volume tail. In particular the mean of the **first incoming** 81-path squared discrepancy per fine site is at most $28\mathbb E_\beta E/V$ at every depth. Control of a later incoming field needs its own plaquette estimate, since its marginal includes the intervening normalized gauge kernels and the final Pfaffian.
