# Exact two-sided Dirac stencils in the negative Wilson sea

Take the original signed thermal lattice with $g^2=K/\log N$, and a real bare mass $m$ with $|m|\le Cg^2$. In one central spatial slice choose neighboring sites $x,y=x+e_1$. On their two spatial stars keep every bond except the bond $xy$. Join the two stars by the single bond from $x+e_2$ to $y+e_2$. These selected bonds form a tree. Extend it by the two vertical spokes from each of $x,y$ to its immediate temporal neighbors. Use transport in this tree to give all endpoint colors one common root. The missing bond's adjoint matrix $V$ in this frame is the adjoint holonomy of the elementary spatial plaquette, with one of its two orientations. Every other bond incident at $x$ or $y$ has identity rooted matrix. Move the thermal seam outside these three slices.

Let $D_0$ be the flat massless Wilson matrix, $h$ the row at $x$, and $v$ the column at $x$ plus $a$ times the column at $y$, where $a$ is real. Both act by the spin and color identity. Use as external gluino rows $hD_0$ and $D_0v$, with their actual tree transports as prescribed above. Call the original barred two-gluino cofactor evaluated on these rows, traced over spin and color and divided by $12$ and by the signed partition, $L_N(m,a)$. Its flat massless value is $L_{\rm flat}(0,a)=\operatorname{tr}(hD_0v)/12=4-a/2$. Then uniformly on every compact interval of $m/g^2$,

$$
 \frac{L_N(m,a)-L_{\rm flat}(0,a)}{g^2}
       =-\frac{m}{g^2}-a\frac{1+4H}{8}+o(1),\qquad
 H=\int_{[-\pi,\pi]^4}\frac{W(p)}{D(p)}\frac{d^4p}{(2\pi)^4}.
$$

Here $W$ is the flat scalar Wilson term and $D$ the squared singular value. In particular a real negative zero of the subtracted source at $a=2$ satisfies

$$
                    \frac{m_N}{g^2}\longrightarrow-\frac{1+4H}{4}<-\frac14 .
$$

This source has fixed fine support. Its mass shift depends explicitly on its dressing parameter $a$.

**Polynomial reduction.** Write $P$ for the oriented compact-background Majorana Pfaffian and $J$ for the original two-field barred cofactor. Polynomial continuation of the identity on invertible fibers gives $D_UJ=JD_U=P I$, including at every singular background. Let $E=h(D_0-D_U)$ and $E'=(D_0-D_U)v$ in the rooted patch. Expansion gives the identity in the original Berezin integral

$$
                (hD_0)J(D_0v)=P hD_0v+P E v+E J E'.
$$

All temporal differences in $E,E'$ are zero by the vertical spokes. The two error rows are supported on the central slice, so this equality reduces both the vacuum term and the two-field term to their original positive single-slice transfer representation. No lower bound on the smallest background singular value enters.

For fixed $m/g^2$ the terms in $EJE'$ containing $m$ have expectation $O(|m|g+m^2)$: the [same-slice coherent bound](signed_slice_gluino_hierarchy.md) dominates the absolute source expectation conditioned on the slice field by a constant times both row norms, and $\mathbb E\|V-I\|^2=O(g^2)$ by the [spatial curvature law](signed_spatial_curvature_law.md) and the [mean defect](physical_plaquette_coefficient.md). The mass term in $Ev$ is exactly $-m$. For the remaining quadratic terms the [equal-time gluino theorem](signed_slice_gluino_hierarchy.md) permits the flat free cofactor after division by $g^2$. Here is the integrability step explicitly. With the fundamental plaquette written as $qI-i\sigma_j v^j_P$, the [positive slice defect mean](physical_plaquette_coefficient.md) yields $\mathbb E\beta(1-q)\to3/4$. Weak convergence gives $\beta(1-q)\Rightarrow |G|^2/2$, with $G$ centered of covariance $I_3/2$. These nonnegative variables are uniformly integrable by convergence of their means. Moreover $\|V-I\|^2\le 8(1-q)$. Thus the scaled quadratic weights can first be truncated, passed to the pure flat cofactor times the true gauge marginal, and then untruncated. This applies also to all individual matrix components and their ordered products. With $A$ the antisymmetric three-color matrix acting by cross product with $G$ up to the orientation sign, $(V-I)/g\Rightarrow A$ and $\mathbb E\operatorname{tr}_{\rm adj}(A^2)/3=-1$. Exactly $\operatorname{tr}_{\rm adj}(V-I)/3=-4|v_P|^2/3$, so its scaled mean divided by $g^2$ tends to $-1/2$.

**Two pairs.** For $h=\delta_x$, $v=\delta_x$, the offdiagonal errors reach $y$ with spin factors $P_-=(I-\gamma_1)/2$ and $P_+=(I+\gamma_1)/2$. The flat center block $G_0(y,y)=HI$ gives $P_-HI P_+=0$. The single-hop term $Ev$ has only its mass contact.

For $h=\delta_x$, $v=\delta_y$ the offdiagonal errors are both $P_-(V-I)$, with the middle cofactor from $x$ to $y$ in matrix order $G_0(y,x)$. The single-hop term is $P_-(V-I)$ and there is no mass contact. Its normalized traced scaled expectation is $-1/4$. The middle cofactor contributes $-s$, where

$$
 s=\tfrac14\operatorname{tr}_{\rm spin}(P_-G_0(y,x))
   =\frac{4H-1}{8}.
$$

Indeed the normalized trace of $D_0 G_0=I$ at $x$ is $4H-8s=1$, all eight oriented hops giving the same trace by hypercubic symmetry. Combining the two pairs gives the displayed coefficient. The result for any convergent sequence $m/g^2$ on a compact interval implies the claimed uniform estimate by compactness. The finite-cutoff subtracted source is real by spin conjugation and adjoint-color reality, and continuous because its numerator is polynomial and the thermal transfer partition strictly positive for these masses. Applying the intermediate value theorem on either side of $m/g^2=-2(1+4H)/8$ proves existence of the stated zero. Since $H>0$ it lies strictly below the entire [signed microscopic window](sign.md)'s lower endpoint $-d_0/2$, for which $d_0/(2g^2)<1/4$.

The positive-mass or accretive calculation is unnecessary for this stencil. The central spatial cofactor still contains the complete signed dynamical sea, whereas the free number $H$ enters only after the two residual hop errors have supplied both powers of $g$. A relation between this tunable short-distance condition and a mass from a physical-scale supersymmetry Ward identity would require an additional argument.
