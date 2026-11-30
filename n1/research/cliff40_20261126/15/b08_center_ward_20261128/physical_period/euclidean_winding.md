# The spatial tail of the signed Ward source and the sixteen spin structures

Issue #149, Wilson–Majorana B08/C14, input `0865048`. Li Botao, human operator. OpenAI Codex, calculation. On the original cubic torus use the [signed winding hypotheses](signed_winding.md) with $u=4803/10000$ and $-b/\beta\le m\le0$, $0\le b<u$. Let $R$ be the integral of the absolute undivided two-gluino coefficient divided by the antiperiodic signed vacuum, with one unit row at each specified site. Write $r$ for their coordinate difference in a fundamental cell and $|r|_{\rm per}$ for its shortest periodic Euclidean length. For each fixed $0<c<u-b$,
$$
 R\le C_c\exp[-c |r|_{\rm per}/\beta].                              \tag{1}
$$
The same bound holds after multiplying either row by a bounded clover; its norm enters the prefactor. At $m=-12/(25\beta)$ and the original separation $t=N/3$, the error from omitting every sink at periodic spatial Euclidean distance at least $s N$ has upper logarithmic rate
$$
 -\frac{3}{10000}\sqrt{1/9+s^2}
 \qquad\text{at speed }N/\beta.                                     \tag{2}
$$
For the centered finite spatial Fourier sum of any of the six original rows, continue momentum $p$ to $\beta|\operatorname{Im}p|\le h<u-b$. The upper rate is $-\sqrt{(u-b)^2-h^2}/3$. Take spatial offsets in the centered periodic cell with a fixed tie convention; at allowed real momenta this is the original Fourier row. Equations (1)–(2) concern the full signed law and absolute source integrals.

## A bond identity for the Wilson tilt

Write $W$ for the covariant half-Laplacian with arbitrary unitary spin seams, and $P$ for the original defective-site projection. Choose nonnegative axial budgets $v_\mu$ with $\sum_{\mu\;{\rm axes}}v_\mu^2=1$. For a real diagonal tilt with signed logarithmic change $h$ on a forward bond in direction $\mu$, suppose $|h|\le\alpha v_\mu$. At the two ends put $p=\psi_x$ and $q=T_\mu\psi_{x+\hat\mu}$, using the unitary adjoint link and seam transport. The Hermitian change of the paired Wilson hops is $-\operatorname{Re}\langle p,Bq\rangle$, where $B=(\cosh h-1)I\pm\sinh h\,\gamma_\mu$; the sign is fixed by the choice of forward shift. Exactly,
$$
 -2\operatorname{Re}\langle p,Bq\rangle
 =\langle q-p,B(q-p)\rangle-\langle p,Bp\rangle-\langle q,Bq\rangle .
$$
The bond's first term is bounded below using $B\ge(e^{-\alpha}-1)I$. At a site the two adjoining half-contributions on each axis have averaged scalar coefficient at most $\cosh(\alpha v_\mu)-1$ and averaged Clifford coefficient of modulus at most $\sinh(\alpha v_\mu)$. Transport acts trivially on spin. By the even power series the scalar costs sum to at most $\cosh\alpha-1$, and the Euclidean length of the Clifford coefficients is at most $\sinh\alpha$ since $\sinh(\alpha v)\le v\sinh\alpha$ on $[0,1]$. The square of a real Clifford combination is its squared Euclidean length times the identity. Thus for the tilted auxiliary operator
$$
 \operatorname{Re} A_{\rm tilted}\ge e^{-\alpha}W+d_0P+
       [m-(e^\alpha-1)]I
 \ge \theta W+\big[m+(e^{-\alpha}-\theta)d_0-(e^\alpha-1)\big]I,
 \qquad d_0=u/\beta .                                                 \tag{3}
$$
Here $0<\theta<e^{-\alpha}$; the Neumann floor on the good boxes and $d_0P$ on the defective ones give the second inequality. Any unitary spin seam can be removed by a site phase inside each open Neumann box. The heat estimate for $\theta W+\eta I/\beta$ uses the same scalar closed walks in all twists.

Choose $\alpha=c/\beta$ with $c<u-b$. For fixed sufficiently small $\theta,\eta>0$, the bracket in (3) exceeds $\eta/\beta$ eventually. For the fixed positive endpoint $m=1/2592$, put $M=\log(1+m)$ and choose $\alpha=M+c'/\beta$ with $c'<u/(1+m)^2$. The bracket times $\beta$ then tends to $u/(1+m)-\theta u-(1+m)c'$. Thus the same floor holds there. This retains the auxiliary kinetic term in the [positive-mass Clifford comparison](positive_endpoint_spatial_tube.md#sharp-tilt-of-the-fine-wilson-operator).

For the periodic two-site estimate choose a tilt equal to $\alpha$ times the sum of the four axis distances from the source weighted by $v_\mu$. Set $v_\mu$ equal to the corresponding periodic displacement magnitude divided by $|r|_{\rm per}$ when this length is positive. Then the exponent from the two external slots is exactly $\alpha |r|_{\rm per}$. At coincident points use the unweighted floor. The [bordered determinant and minimum-modulus argument](signed_temporal_decay.md#removing-the-mass-corrections-in-a-bordered-determinant) gives the same integrated defect factor $1+o(1)$ and bounded single-site row costs, proving (1). Summing absolute values over at most $N^3$ sink sites and using $t,t\pm1$ proves (2) as $c\uparrow u-b$. For $h<c$ the Fourier phase costs at most $\exp(h|\boldsymbol r|/\beta)$ and
$$
 c\sqrt{t^2+|\boldsymbol r|^2}-h|\boldsymbol r|\ge t\sqrt{c^2-h^2}.
$$
This yields the stated complex-momentum bound.

## Resolving all four winding parities

Denote by $A$ a subset of the four axes. For any one-site pair with displacement $r$ in fixed lifts, define the sector distance
$$
 d_A(r)=\min_{\substack{k\in\mathbb Z^4\\k_\mu\ {\rm odd}\ \Leftrightarrow\ \mu\in A}}|Nk+r|_2 .
$$
The sector coefficient is the sum over all sixteen real spin closures, weighted by $1/16$ times the product of their seam signs on $A$. This component of the vacuum, in the actual antiperiodic signed-vacuum units, has absolute integral at most $C\exp[-\alpha' N\sqrt{|A|}]$. For the two marked local rows the bound is $C\exp[-\alpha'd_A(r)]$. Here $\alpha'=\alpha-\varepsilon/\beta$ for fixed $\varepsilon>0$ sufficiently small. Reversing the sign of $r$ leaves $d_A$ unchanged. Changing a lift by one period in direction $\mu$ exchanges the sector label with its symmetric difference with $\{\mu\}$. The same physical antiperiodic temporal and periodic spatial closures are retained when summing the components with their original signs.

To prove the bounds give all four forward seams fugacities $w_\mu$ and their reverses $w_\mu^{-1}$. The auxiliary determinant has no zero on the complex region $|\log|w||_2\le N\alpha$, where the norm is on the four real logarithms. Distribute each modulus equally on its axis, and keep arbitrary unit phases. Equation (3) applies with $v$ parallel to the vector of absolute logarithms. The four logarithmic derivatives are bounded by $C N^3\beta$ there as in the [one-seam trace estimate](signed_winding.md#an-annulus-for-the-auxiliary-oriented-determinant). The determinant is positive on the full unit torus by accretivity and $\gamma_5$-Hermiticity, so its winding along each of the four coordinate circles is zero. Its holomorphic logarithm exists on the region: the exponential cover is a convex tube, and continuing a logarithm around each period gives these four zero increments. The derivative has no constant Laurent term in each logarithmic derivative, by periodicity of the primitive. For nonzero index $k$ choose radii with logarithms $N\alpha k/|k|_2$. The Laurent coefficient of the logarithm is bounded by $C N^3\beta e^{-N\alpha |k|_2}/\max_\mu |k_\mu|$, using the derivative in a direction attaining that maximum. On the smaller region $|\log|w||_2\le N\alpha'$ the nonconstant sum is $o(1)$ since there are $O((l+1)^3)$ indices with $l\le |k|_2<l+1$. The determinant divided by its antiperiodic auxiliary value is uniformly bounded there.

Introduce the complex defect-restoration parameter $z$ as in the one-seam proof. For a balanced Dirac border with one external row and column, distributing constant axial logarithms $h_\mu$ multiplies the minor by $e^{h\cdot r}$. The Laurent integral for $k$ contributes $e^{-Nh\cdot k}$. The coefficient before distribution is thus bounded by $C e^{C d_0 v}e^{-\alpha'|Nk+r|_2}$ by taking $h$ parallel to $Nk+r$, with length $\alpha'$; here $v$ counts the defective fine sites, in this display only. With no marked rows use $r=0$. Both orientations of the marked border are included in the Majorana expansion. Summing a parity class costs at most a fixed multiple of $e^{-\alpha'd_A(r)}$. Indeed $d_A(r)\le2N$, $|r|\le2N$, and for $|k|\ge5$ the excess $|Nk+r|-d_A(r)$ is at least $N(|k|-4)$. The finite remaining terms have bounded multiplicity. The constants hold on any fixed disk in $z$.

At each real closure $\sigma$ write $F_\sigma$ for its vacuum Pfaffian polynomial in units of the same antiperiodic auxiliary Pfaffian, and $p_\sigma$ for the marked undivided polynomial in those units. The previous bounds apply to the sector coefficients of $F^2$ and $Fp$. A hat below means the sixteen-term signed average defining a sector. First, every distinct pair $F_\sigma^2-F_\tau^2$ costs $e^{-\alpha' N}$ up to the common defect factor, since the constant mode cancels. Dividing by $F_\sigma+F_\tau$ on a minimum-modulus circle proves the same for $F_\sigma-F_\tau$; their sum at $z=0$ is bounded below by the auxiliary determinant comparison and positive orientation. Thus every nonconstant coefficient of $F$ costs $e^{-\alpha'N}$. Write $f_0=\widehat F_\varnothing$. For nonempty $A$, the exact identity
$$
 2 f_0 \widehat F_A=\widehat{F^2}_A-
  \sum_{\substack{B\ne\varnothing,A\\\rm parity\ subsets}}
        \widehat F_B\widehat F_{A\mathbin{\triangle}B}
$$
improves the cost to $e^{-\alpha' N\sqrt{|A|}}$, because every product in the sum already costs $e^{-2\alpha'N}$ and $\sqrt{|A|}\le2$. Here $\triangle$ is symmetric difference. Division by $f_0$ is legitimate on a new circle since $f_0(0)=1+o(1)$.

For the marked polynomial use the identity on the finite group of closures
$$
 f_0^2p=f_0(Fp)-(F-f_0)(Fp)+(F-f_0)^2p .
$$
The single convolution in sector $A$ costs $e^{-\alpha'd_A(r)}$, by $N\sqrt{|B|}+d_{A\mathbin{\triangle}B}(r)\ge d_A(r)$ from addition of the two image vectors. The double term costs $e^{-2\alpha'N}$ using bounded individual marked polynomials up to the defect factor, from separate one-seam-free minimum-modulus division of $F_\sigma p_\sigma$ by $F_\sigma$. This suffices since $d_A(r)\le2N$. Divide by $f_0^2$ and extend to $z=1$. In this finite sequence of divisions take the previous bounds on larger fixed disks: to obtain a radius-$R$ bound, input the radius-$8R$ estimates and divide on a circle of radius between $R$ and $2R$. The defect factor remains $C e^{C d_0 v}$. Integrating it as in the [signed winding proof](signed_winding.md) finishes the full sixteen-closure estimate through all physical Pfaffian zeros.

At $-12/(25\beta)$ the difference of the two physical thermal closures in a two-gluino row only uses sectors with temporal winding. With the seam on the longer temporal arc their distances are at least $\sqrt{(N-t)^2+|\boldsymbol r|_{\rm per}^2}$. The odd-long-arc part of the spatial tail in (2) consequently has upper rate $-(3/10000)\sqrt{4/9+s^2}$. Integrating the original October transitions, or multiplying their whole-history response by a common readout of modulus at most one, preserves these absolute integral bounds. The unrestricted Ward ratio still requires the sign of the retained rows.

[Clifford and discrete Fourier checks](check_euclidean_winding.py) · [Independent calculation](../reviews/euclidean_winding_scope.md)
