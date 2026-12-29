# An explicit weak trajectory after the extended scalar limit

We compare both residual gauge laws of [Extended mass (2)](extended_mass.md) to a Gaussian on **all** the exact plaquette coordinates, with the flat variables kept. This includes the complementary Pfaffians of the original vertex, all possible central-component lifts, and the flux error. It gives an explicit sufficient condition on the coupling after the first soft limit. It is not a fixed-coupling statement for the photon.

## 1. Statement

Take even side $n$, $V=n^4$, the original $G$ and its Haar and metric conventions. Use the restricted plaquette weight on $H=Z_G(T)$, $T=H^0$ a central torus. Keep the simultaneous support and Wilson gap of the extended model. This group includes disconnected central extensions. Put $F=H/T$ (finite), $\mathfrak t=\operatorname{Lie}T$, $\Lambda=\ker(\exp:\mathfrak t\to T)$ and $r=\dim T$. Normalize the plaquette weight by its value at the identity. This changes neither law. Work with $g>0$ and
$$
                             g^2 n^4\longrightarrow0 .              \tag{1}
$$
All constants below may depend on $G$, its pricing representation, the collar and the fixed list, and are independent of $n,g$ in this range.

Let $E=\operatorname{im}d_1$ be the real exact two-cochains for the ordinary cellular coboundary on this periodic box with coefficients in $\mathfrak t$. Use the metric sum over the positively oriented plaquettes. Write $\gamma_E$ for its standard centered Gaussian. The target law is:

1. Take a **based** ordered commuting four-tuple in $F$ which admits commuting lifts in $H$, uniformly over those tuples. Take independent Haar torus translations of any such four lifts. Use the resulting flat $H$ connections $U$, with site-frame Haar if required. This is the reference probability $d\nu$. For the original vertex weight it by
$$
                   \mathcal P_n(U)
                    =\left(\frac{\det(1-D_{\mathfrak m}(U))}
                                     {\det(1-D_{\mathfrak m}(1))}
                      \right)^{h/2}                                \tag{2}
$$
   and normalize once, where $h=2$ or $4$ is the number of spinors. For the filtered vertex set $\mathcal P_n=1$. Call the resulting probability $\nu_n$.
2. Independently sample $X\sim\gamma_E$. The physical plaquette coordinates are $Y=g X$ in a fixed small exponential chart. The torus field with zero flat part and curvature $X$ is $A=d_1^\dagger X$, meaning the minimum-norm inverse on $E$. This is orthogonal to gradients and constants. The actual corresponding links are $U'=U\exp(g A)$.

Identify small, exact-sheet configurations with $(U,X)$ by this rule. Put the other configurations at a separate symbol. All statements use the residual compact laws, with the same physical link weight as in (2) of Extended mass. The target has no mass at the separate symbol. For either choice, writing $\mu_{n,g}$ for the actual measure in these coordinates,
$$
 \boxed{\displaystyle
    \int (1+|P(X)|)\,
         |d\mu_{n,g}-d\nu_n\,d\gamma_E|
                       \le C_P\,g^2 n^4 .}                          \tag{3}
$$
Here $P$ is any polynomial of bounded degree in a fixed number of linear forms of $X$ with bounded Euclidean coefficient norms and bounded polynomial coefficients. At the separate symbol put $P=0$. In fact its mass, and the error from any fixed polynomial in $1/g,n$ there, are $O(e^{-c/g^2})$. One can include bounded flat-holonomy spectators in (3). No convergence of the two different flat-holonomy laws to one another is asserted.

## 2. Flux and local charts

We detail the measure reduction to cover central extensions and an inherited collar. Choose a fixed small chart at identity in $T$, of radius $\epsilon$, on which the face density is positive and six logarithms cannot sum to a nonzero lattice vector. A plaquette outside this chart costs $e^{-c/g^2}$ by faithfulness of the pricing representation, compactness and the maximal convolution value at the identity. No assumption that the *whole* inherited collar fits the chart is needed.

In the chart the projection to $F$ is flat. Keeping a basepoint, the component field is determined by $V-1$ site transports and an ordered commuting tuple in $F$. Transfer by the site transports and choose lifts of the four seams in $H$. The components act trivially on $T$. Commutators of seam lifts are constant elements of $T$ and are independent of choices of lifts. The period through a coordinate two-torus equals the corresponding commutator, up to the orientation convention. In particular the real logarithms are closed by the cube identity. Their harmonic parts are constant on each plane, equal to $(\ell+\lambda)/n^2$ for the corresponding real commutator angles $\ell$ and $\lambda\in\Lambda$. This is the central case of [Component torus (2)](component_torus.md). Because there are $n^4$ plaquettes of each orientation, the Euclidean length of any nonzero harmonic part is bounded below by a fixed positive number, over this finite list of angle cosets. A zero harmonic part is allowed just for the tuple with vanishing **all** commutator classes, i.e. commuting lifts. There can be many such tuples.

Outside the chart or on a nonzero harmonic sheet one has
$$
                   \sum_p \|1-L(h_p)\|_{\rm HS}^2\ge c_0>0 ,
$$
with $L$ the pricing representation, by its injective differential in the chart. To bound the bad integral reserve half the gauge exponential for this loss. Choose $3(V-1)$ independent plaquette positions in the real cellular map on a scalar torus. This is its rank since the kernel on links consists of $V-1$ gradients and four constants. For **any** fixed component links, on these chosen plaquettes the random toral factors of product Haar give independent probability Haar on their corresponding $T$ cosets. Indeed the selected coboundary rows have full real rank and the image is a connected full-dimensional subtorus, hence the whole target. Centrality makes the fixed part just a coset translation. On any such coset the integral of the other half of the face exponential is at most $C g^r$, by the quadratic bound at identity or the gap on the finitely many other components. Discard the remaining factors bounded by one. By [Complementary variation (3)](complement_variation.md), the determinant ratio for a supported, possibly nonflat, field is at most $e^{C V}$ since $\|1-D\|\le1$. Thus the bad integral is at most
$$
                  e^{-c/g^2+C V}g^{\dim E}.                         \tag{4}
$$
This estimate avoids a spurious loss $g^{-\dim E}$ on normalizing.

On good configurations at fixed tuple, the torus coboundary pushes probability Haar to Haar on its image. On the exact logarithm chart this gives $g^{\dim E}dX/b_2$ where $b_2$ is the covolume of $E\cap C^2(\Lambda)$ in $E$. As in [Component torus section 1](component_torus.md), no index of unsaturated integer boundaries multiplies this value. In particular $b_2\le e^{C V}$, since a basis of the real image can be chosen from the images of lattice basis columns of bounded length and its integral span is a sublattice. The remaining conditional Haar is that of flat torus links. Subtracting the minimum-norm lift $g A$ gives the prescribed independent Haar offsets of the four commuting lifts and Haar of the based site frames. Each based tuple has the same component count $|F|^{V-1}$ before the probability normalization $|F|^{-4V}$. As $T$ is central, the remaining based orbit choices, including the component site frames, carry no further dependence on $X$ or the lifts. This proves the stated reference description. The total good normalization is bounded below by $e^{-C V}g^{\dim E}$ as shown next. This and (1) give the normalized assertion after (4).

## 3. Bosonic comparison on the exact sheet

The negative logarithm of the normalized plaquette weight in the small chart has the form
$$
        U_g(x)=\tfrac12|x|^2+R_g(x),\qquad
        |\nabla^i R_g(x)|\le Cg^2
                        (|x|^{4-i}+|x|^{2-i}),\quad 0\le i\le2,    \tag{5}
$$
where $Y=g x$. This uses the trace metric of Regulator (1) and smooth evenness of the positive collar at identity. Extend it to the full real space by multiplying the remainder by a smooth radial cutoff one up to $|gx|=\epsilon$, zero past $2\epsilon$, using the expansion on a slightly larger chart. With $\epsilon$ small, all interpolating potentials between the Gaussian and the extension, restricted to $E$, have Hessian bounded below by $c I$, uniformly for small $g$. This follows from (5) and the cutoff derivatives, whose additional Hessian cost is $O(\epsilon^2+g^2)$.

Let $\mathbb E_s$ denote expectation on $E$ with potential $\|X\|^2/2+s\sum_p R_g(X_p)$ using this extension, $0\le s\le1$. For every real linear form $z$,
$$
                \mathbb E_s e^{(z,X)}
                       \le \exp(\|z\|^2/(2c)).                      \tag{6}
$$
Use [Torus (9)](torus.md) also for the linearly tilted potential, since the same lower Hessian bound holds. The second derivative of the log generating function is the tilted variance. Integrating twice from zero gives (6) by evenness of the original law. Thus all moments of each site variable and the linear forms in (3) are bounded, uniformly. Cauchy-Schwarz and (5) now give
$$
         \mathbb E_s\left[(1+|P(X)|)
                       \left|\sum_p R_g(X_p)\right|\right]
                                     \le C_P g^2 V .              \tag{7}
$$
Integrate the derivatives of the partition function logarithm and the normalized density in $s$. The extended partition function relative to the Gaussian is $1+O(g^2 V)$ and the weighted variation from the Gaussian is $O_P(g^2 V)$. By (6) and a union bound the mass of the part outside the small chart is $O(V e^{-c'/g^2})$ with the same fixed-polynomial convention. This is a statement about an extension used for the estimate only; the original large excursions were handled by (4).

## 4. Restoring the charged determinant

Let $B=d_1^\dagger$ on $E$. On each nonzero Fourier mode its nonzero singular values are
$$
        \Big(4\sum_\mu\sin^2(p_\mu/2)\Big)^{-1/2}.
$$
Consequently $\|B\|\le C n$ and $\|B\|_{\rm HS}^2\le C n^4$ by the four-dimensional shell count. These different norms are useful here. For any fixed $\lambda>0$, by an independent standard real Gaussian $\xi$ on the link space and (6),
$$
 \begin{split}
     \mathbb E_s e^{\lambda g^2\|B X\|^2}
       &=\mathbb E_\xi\mathbb E_s
                    e^{\sqrt{2\lambda}g(B^T\xi,X)}
        \le \det(I-2\lambda g^2 B B^T/c)^{-1/2}
        \le e^{C_\lambda g^2 V}.                                   \tag{8}
 \end{split}
$$
The last inequality uses $g^2 n^2=o(1)$ and the trace bound. Also $(\mathbb E_s\|BX\|^{2j})^{1/j}\le C_j V$ for each fixed positive integer $j$, by applying (6) on each singular coordinate and the triangle inequality in $L^j$. On the small sheet the Wilson gap applies and $A=BX$ has zero componentwise average. By [Complementary variation (1)](complement_variation.md), the cost of changing (2) from $U$ to the actual links, integrated against the extended gauge law on that sheet with $1+|P|$, is at most
$$
              C\,\mathbb E_1 (1+|P|)\,
                     g^2\|B X\|^2 e^{C g^2\|B X\|^2}
                                \le C_P g^2 V                       \tag{9}
$$
by Hölder and (8). This bound also covers the case of a flat zero. No charged fermion insertions are included.

The flat mass $\int\mathcal P_n\,d\nu$ is bounded above and below independently of $n$. The upper bound follows from Complementary variation. For the lower bound use the trivial component tuple and any sufficiently small fixed open set of torus holonomies at identity. The AP angles there stay away from resonance for all characters. [Fifteen corners (2)](higgs_reduction_limits.md) and [Holonomy (2)](holonomy.md) give a positive lower bound, and this set has fixed positive $\nu$ probability. Equations (7)–(9) thus give a positive constant lower bound for the corresponding mass on the exact sheet relative to its unweighted Gaussian integral. With section 2 this supplies the normalization bound used after (4). They also give (3) after division. The filtered case just omits (9).

This proves the comparison for arbitrary compact global forms with the stated adjoint matter. For applications to the light sources see [Extended continuum](extended_continuum.md). The scale (1) is a sufficient condition, with $g=n^{-3}$ one example. No perturbative beta function for four-dimensional interacting $\mathcal N=4$ is inferred from this choice.
