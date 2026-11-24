# A finite-range native partial contact with a regular flat all-site action

On the original native all-site block use its actual projected compact links $U$ and its raw site matrix $D$ in the [deconvolution calculation](../deconvolution/deconvolved_density.md). For the adjoint covariant shift $T_\mu$ on these links write
$$
 \Delta_U=\sum_{\mu\ {\rm axes}}(2I-T_\mu-T_\mu^\dagger),\qquad
 t=I-\Delta_U/16 .
$$
The norm of $\Delta_U$ is at most sixteen. Thus $0\le t\le I$; it is real, spin independent and has nearest-neighbor range. Multiply the raw source polynomial by $\exp(\eta^Tt C^{-1}\eta/4)$ and invert its Berezin Fourier transform on **all** source coordinates. On transforming back, multiplication by $\exp(\eta^T(I-t)C^{-1}\eta/4)$ recovers the exact original contact-removed physical polynomial, including all higher and saturated coefficients at any fixed terminal $U$. This is a source-coordinate change with a finite-range inverse correction. It uses the original contact normalization.

**Body and precision at fixed fine links.** The massless raw native matrix obeys $D^\dagger+D=D^\dagger D$, $\|D\|\le2$ and is normal with spectrum on $|1-z|=1$. The polynomial Gaussian transform has body, relative to the original lifted density,
$$
 \frac{\operatorname{Pf}[C(I-t^{1/2}Dt^{1/2}/2)]}{\operatorname{Pf}(C)}
 \ge0.
$$
Indeed at invertible $D$ the new stripped covariance is $D^{-1}-t/2$. The square of the Gaussian body ratio is therefore $\det(I-tD/2)=\det(I-t^{1/2}Dt^{1/2}/2)$. The congruence with $t^{1/2}$ ensures the displayed Majorana matrix is skew even when $tD\ne Dt$. Continuation from $s=0$ in $st$, $0\le s\le1$, fixes its sign: for $s<1$ the matrix is invertible and its Pfaffian ratio is real by the usual real Majorana/quaternionic structure, starting at one. The Gaussian identity for singular $D$ follows by its complementary-minor polynomial identity or by a positive-mass limit. Wherever $I-tD/2$ is invertible, the fixed-field precision $S$ and its exact contact identity are
$$
 S=D(I-tD/2)^{-1},\qquad
 S+S^\dagger=S^\dagger(I-t)S .
$$
Multiplying the second equality by $I-D^\dagger t/2$ and $I-tD/2$ gives $D+D^\dagger-D^\dagger tD=D^\dagger(I-t)D$.

The body is zero precisely if a nonzero retained vector $v$ satisfies both $Dv=2v$ and $\Delta_U v=0$. In fact $tDv=2v$ forces equality in $\|tDv\|\le\|Dv\|\le2\|v\|$. On the native circle only the eigenvalue two has modulus two, so $Dv=2v$ by normality. Then $tv=v$. The converse is immediate. The covariant Laplacian nullspace is the space of parallel site sections, since its form is the sum of the squared covariant differences. When there is no parallel adjoint color, the body is strictly positive on every hidden fine field. At fixed such $U$ one has the finite bound $\|S\|\le 2/(1-\|t\|)$. On a connected periodic coarse graph containing two independent loops, Haar-almost every $U$ has this property: after fixing a spanning tree, two independent Haar chord holonomies have distinct rotation axes almost surely and hence no common fixed adjoint vector. The coarse pushforward with the original conditional edge-product Haar restriction is absolutely continuous with respect to coarse Haar. Thus the integrated body is strictly positive on almost every coarse fiber with positive lifted weight. At the identity coarse links, covariantly constant spinors are the ordinary constants and the flat hidden configuration has $D=0$ there. The body is strictly positive on its fine neighborhood by continuity, so its integral is positive at that exceptional coarse point as well, for every finite $g>0$ and either native action.

**Uniform flat-field locality.** At identity fine links, $t(p)=1-\sum_\mu(1-\cos p_\mu)/8$ in the Brillouin torus of the retained lattice. Its value is strictly below one away from the origin. The original $D(0)=0$ and $\|D(p)\|\le C|p|$ near zero: this follows from the [physical low-band estimate](physical_low_band_mass.md) and $D(p)^{-1}=I/2+G(p)$. Thus $I-t(p)D(p)/2$ has inverse uniformly bounded over the entire continuous Brillouin torus; compactness away from a fixed neighborhood of zero gives the far-momentum bound. At a nonzero Nyquist corner $D=2I$ and $1-t(p)>0$. The original gapped native lift gives an exponentially local free $D$ with volume-independent constants ([one-cell factorization and local resolvent](../../../../fermion_refinement.md)). Equivalently its free Fourier symbol is bounded holomorphic on a complex strip of fixed width, and the gap just obtained persists on a smaller strip by continuity. The same is true of $S(p)$, giving an exponentially summable real-space kernel uniformly over cubic periods by periodization. On the low band its Hermitian part obeys
$$
 0\le \tfrac12(S(p)+S(p)^\dagger)
 =\frac{\sum_{\mu\ {\rm axes}}(1-\cos p_\mu)}{16}
                    S(p)^\dagger S(p)
 \le C |p|^4 I .
$$
In particular this source-faithful, finite-range partial deconvolution has a uniformly local flat all-site action and a vanishing mass coefficient there. The completed contact-removed action at the same nonzero corners is singular.

After fine gauge integration the complete interacting logarithm includes higher coefficients. Its discrete axial rule in these coordinates retains the residual contact $(I-t)C^{-1}/2$: in the axial divergence the derivative-pair contraction on higher coefficients is weighted by $I-t=\Delta_U/16$. Such contracted internal rows need not be soft, even when the two external rows have small momentum. The displayed fixed-field identity therefore does not alone give an interacting all-site mass theorem. In particular the bound $2/(1-\|t\|)$ on irreducible fibers need not be uniform as the holonomies approach a reducible set or the periods grow.
