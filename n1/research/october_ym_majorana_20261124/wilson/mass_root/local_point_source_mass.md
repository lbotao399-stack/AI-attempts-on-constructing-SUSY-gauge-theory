# A finite-volume mass zero from local Wilson bilinears and one site source

OpenAI Codex. On a fixed four-dimensional thermal Wilson torus with every fine period at least three, let $V$ be its site count. Use the [physical Wilson operator and normalized source measure](../../../stage30_20261124/wilson/ward/current_and_ward.md), with covariant shifts $T_\mu$ including the temporal seam. Denote
$$
 \nabla_\mu=(T_\mu-T_\mu^\dagger)/2,\qquad
 H=\sum_{\mu\ {\rm axes}}[I-(T_\mu+T_\mu^\dagger)/2],\qquad
 A=\sum_{\mu\ {\rm axes}}\gamma_\mu\nabla_\mu,\qquad
 B=-\sum_{\mu\ {\rm axes}}\nabla_\mu^2 .
$$
Thus $D_W(m)=m+H+A$, $H\ge0$, $A^*=-A$. At a fixed site $o$ take the scalar-source insertion $\exp[-\lambda(o)^TC\lambda(o)/2]$, a polynomial of degree at most twelve in the original variables. Its Gaussian combines with the ordinary Wilson density to yield $L=m+H+P_o+A$ with $P_o$ the orthogonal site projection acting identically on spin and color. These are source coefficients of the original signed thermal functional, with the same original physical denominator. One may average the complete numerator and denominator over $o$ to preserve translations.

Write $P_L=\operatorname{Pf}(CL)/\operatorname{Pf}C$, with its original orientation. For either $J=A$ or $J=B-(H+P_o)A$, the integrated quadratic insertion uses the original complementary Pfaffian coefficient
$$
 I(J)=\int e^{-S_W/g^2} P_L\operatorname{Re}\operatorname{Tr}[J L^{-1}]\,dU .
$$
At a singular matrix this expression has its continuous unnormalized minor interpretation. The trace is obtained by summing ordered $\lambda\bar\lambda$ coefficients with kernel $J$; the common original physical partition can be restored to both $I$'s. Each kernel of $J$ connects original endpoints over at most two fine hops. The single site source and each traced bilinear are gauge invariant. No winding source or holonomy selection is required.

## Exact contact and positivity

Choose a spanning tree with path length at most $l\ge1$ from $o$ to any site. For every gauge field the telescoping covariant difference along its paths gives
$$
 \|\psi\|^2\le2V\|\psi(o)\|^2+
              4Vl\langle\psi,H\psi\rangle .
$$
Let $\delta=\min\{1/2592,1/(8Vl)\}$. The full Hermitian part $S=m+H+P_o$ is at least $(8Vl)^{-1}I$ for $|m|\le\delta$, on every gauge field. In particular the true local-source Gaussian has $P_L>0$ by accretivity, continuation in $m$, and the original positive large-mass orientation. Writing $i t_i$ for the purely imaginary eigenvalues of $S^{-1/2}AS^{-1/2}$, cyclicity gives
$$
 \operatorname{Re}\operatorname{Tr}(A L^{-1})
   =\sum_{i\ {\rm eigenvalues}}\frac{t_i^2}{1+t_i^2}>0.
$$
Indeed $A\ne0$: each positive nearest neighbor has a nonzero unitary-spin-color hopping entry, distinct from its negative neighbor on these periods. Compactness gives a strictly positive lower bound on $P_L\operatorname{Re}\operatorname{Tr}(A L^{-1})$ throughout this fixed torus and mass interval, uniformly in the gauge field.

Define the mass observable $M_g=I(B-(H+P_o)A)/I(A)$. The actual two-field Berezin equation, cyclic trace and $\operatorname{Tr}A=0$ give
$$
 M_g(m)=m+\frac{I(B+A^2)}{I(A)},\qquad
 B+A^2=\sum_{\mu<\nu\ {\rm axis\ pairs}}
                 \gamma_\mu\gamma_\nu[\nabla_\mu,\nabla_\nu] .
 \tag{1}
$$
For the identity, $B-(m+H+P_o)A=(B+A^2)-L A$ and $\operatorname{Tr}(L A L^{-1})=0$. Thus the departure from $m$ is an original noncommuting curvature insertion. Each signed shift commutator is an elementary parallel-transport difference, with norm at most the maximum adjoint plaquette chord. This chord is at most twice the corresponding fundamental chord. Hence $\|B+A^2\|\le6\sqrt{2S_W}$. This includes plaquettes crossing the thermal seam and all flat holonomies. The numerator of the correction and its first mass derivative, at each gauge background, divided by the pure gauge density are bounded by $C_V\sqrt{S_W}$ using the displayed compact accretive gap.

## Simple zero at large finite inverse coupling

Use normalized pure Wilson gauge expectation only to bound the two unnormalized integrals in (1), dividing both by the same scalar. For $g$ small its partition is at least $c_V g^{12V}$ by taking a product of radius-$g$ link balls about identity; every square there has chord at most $4g$. Since $0\le S_W\le48V$, splitting at $(12V+1)g^2\log(1/g)$ gives
$$
 \mathbb E_{\rm gauge}\sqrt{S_W}
 \le g\sqrt{(12V+1)\log(1/g)}+C_Vg .
$$
The exact physical denominator after this common division has the fixed positive lower bound above and its mass derivative is bounded by compactness. Thus on $[-\delta,\delta]$ both $|M_g(m)-m|$ and $|\partial_m M_g(m)-1|$ are bounded by $C'_V g(1+\sqrt{\log(1/g)})$. For sufficiently large $\beta=4/g^2$ the endpoint signs are opposite and $\partial_m M_g\ge1/2$. There is one simple zero in this interval. The finite source integrals are polynomial in $m$ and analytic in $\beta$, making this zero real analytic in $\beta$ throughout that half-line. Its absolute value is bounded by the same $C'_Vg(1+\sqrt{\log(1/g)})$. The signed thermal mass domain is retained, and the complete finite source polynomials are transported unchanged by the physical normalized blocks. Both estimates are for a fixed torus. Relating this short-path condition to the on-shell axial or supersymmetry Ward mass and controlling it on physical refinement remain open.
