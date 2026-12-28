# A convolution identity for the inherited plaquette collar

An unbroken torus in a nonabelian model inherits the **restriction of the group convolution**. In general it is wrong to convolve the two restricted caps over the torus. We prove an exact formula on the small chart which gives the convexity estimates of [Torus](torus.md) for the inherited weight. It also works for restriction to any subalgebra in exponential coordinates. We give a proof of the needed compact-group wrapping identity, using the Weyl formulas and the Euclidean heat equation, to make clear which support and normalization conditions enter.

## 1. Choice of small chart

Let $G$ be compact Lie with invariant metric, dimension $d>0$, and $dX$ metric Lebesgue measure. Write
$$
   j(X)=\det_{\mathfrak g}^{1/2}
                  \frac{1-e^{-\operatorname{ad}X}}{\operatorname{ad}X}
             =\prod_{\alpha>0}
                      \frac{\sin(\alpha(X)/2)}{\alpha(X)/2}
                   \quad (X\in\mathfrak t)
$$
for the positive square root near the origin, with $\alpha$ real roots, $\operatorname{ad}X$ eigenvalue $i\alpha(X)$. The measure in the chart for probability Haar is $j(X)^2 dX/\operatorname{vol}G$. Use the compact convolution $w=f*f$ of the real even central smooth cap in [Regulator (1)](regulator.md). Suppose its support is inside the exponential of a ball $B$ about zero, with $\exp$ injective on a neighborhood of $\overline{2B}$ and $j>0$ there. For all the finitely many unitaries $R$ in the cap require $\|dR(X)\|_{\rm op}<\pi/2$ on $2B$, and the same for $\operatorname{ad}$ and the faithful Wilson module $L$. Take $B$ small enough that the double ball lies in a normal geodesic chart. All quantities below use $G^\circ$ for the root data.

One can always use this case by taking the additional faithful chord cap of [Common index section 1](common_index.md#1-statement-and-a-choice-of-collar) small enough **before** convolution. Compactness, faithfulness and the local inverse to $\exp$ suffice, also for disconnected groups. This is a choice of bare collar if the original one does not meet these conditions. It prevents extra sheets of the group logarithm. We may also make $2B$ small for a finite list of subgroup logarithm and lattice flux conditions, as used below.

Extend by zero from $B$ and put
$$
         \varphi(X)=j(X) f(e^X),\qquad \Phi=\varphi*_{\mathfrak g}\varphi .
$$
Here the convolution on the right is **Euclidean** using $dX$. Then
$$
        \boxed{\displaystyle
             w(e^X)=\frac{\Phi(X)}{\operatorname{vol}G\,j(X)}
                             \quad (X\in 2B) .}                    \tag{1}
$$
Outside $\exp(2B)$ the function is zero. The radial symmetry needed here is adjoint invariance. Arbitrary highest weights of the finitely many representations in the cap are allowed.

## 2. Proof of the compact convolution identity

First use a connected group. For a smooth invariant function $\varphi$ with small compact support, define its wrapped density by $u(e^X)=\varphi(X)/j(X)$ on the chart and zero elsewhere. Let $\chi_\lambda$ be the character of an irreducible representation with highest weight $\lambda$, let $\rho$ be half the sum of positive roots, and identify Cartan and dual by the metric. With $\widehat\varphi(\xi)=\int_{\mathfrak g}\varphi(Y)e^{-i\langle \xi,Y\rangle}dY$ one has
$$
  \frac{1}{\dim V_\lambda}\int_G u(h)\overline{\chi_\lambda(h)}\,dh
                    =\frac{\widehat\varphi(\lambda+\rho)}
                            {\operatorname{vol}G}.                  \tag{2}
$$
We include the derivation. Write $r=\dim\mathfrak t$, $p=(d-r)/2$ and $\delta(X)=\prod_{\alpha>0}\alpha(X)$. The polynomial $\delta$ is harmonic on $\mathfrak t$. Its Laplacian is skew for the Weyl action, so is divisible by every positive root and has too small a degree. For a smooth invariant function $F$ on $\mathfrak g$ the restriction of its Laplacian to the regular Cartan is $\delta^{-2}\operatorname{div}(\delta^2\nabla F|_{\mathfrak t})$ by the Lie algebra Weyl integration formula and the orthogonality of orbit and Cartan gradients. Equivalently multiply by $\delta$ to obtain $\Delta_{\mathfrak t}(\delta F|_{\mathfrak t})$. The latter identity extends by smoothness. It follows by uniqueness of the Euclidean heat equation on rapidly decreasing data that
$$
        \delta\,(e^{t\Delta_{\mathfrak g}} F)|_{\mathfrak t}
                        =e^{t\Delta_{\mathfrak t}}(\delta F|_{\mathfrak t}) .
$$
For any fixed $t>0$ apply this to $F(Y)=e^{|Y|^2/(4t)}\varphi(Y)$. Cancel the common outer Gaussian and continue the two entire integrals from the real Cartan to the argument $-2it\xi$. The compact support justifies the continuation. One obtains
$$
      \widehat\varphi(\xi)=
       \frac{(2\pi i)^p}{\delta(\xi)}
             \int_{\mathfrak t}\delta(X)\varphi(X)
                                  e^{-i\langle\xi,X\rangle}\,dX     \tag{3}
$$
for regular real $\xi$. The central directions are included unchanged.

To compute the left side of (2), pull back to the algebra, leaving $j(X)\overline{\chi_\lambda(e^X)}$ next to $\varphi(X)$. On the Cartan by the Weyl character and denominator formulas this factor equals
$$
       \frac{\sum_{w\in{\rm Weyl}}\det(w)
                        e^{-i\langle w(\lambda+\rho),X\rangle}}
                                      {(-i)^p\delta(X)} .
$$
The Lie algebra Weyl formula supplies $\delta^2$. A change of variables by $w$ makes all terms equal after the skew sign. The dimension formula $\dim V_\lambda=\delta(\lambda+\rho)/\delta(\rho)$ and (3) give (2) up to one constant independent of $\lambda,\varphi$. Take $\varphi$ to be an invariant approximate identity on the algebra, with integral one, to obtain the stated constant. When $p=0$ the calculation is just the Euclidean Fourier integral for a small chart on a torus. The argument uses the character formula only on weights allowed by the actual group.

The scalar transforms in (2) multiply under group convolution. The Euclidean transforms also multiply. Thus the two sides of (1), using the zero extension of the right side, have identical central transforms for every irreducible. Completeness of the compact characters and continuity prove equality. The supports are in the chart by the group triangle inequality and the support of the ordinary sum. For a disconnected group the support is in the identity component. Probability convolution there gains the factor $\operatorname{vol}G^\circ/\operatorname{vol}G$ on passing to the full group, giving exactly (1). If the cap is normalized by a constant, both sides acquire its square.

## 3. Convexity and bounds at the boundary

The unwrapped $\varphi$ is log concave. Indeed $X\mapsto\|1-R(e^X)\|_{\rm HS}^2$ is convex in the indicated ball. It is the trace of $2-2\cos$ on the Hermitian matrix $-i\, dR(X)$ with spectrum in $(-\pi/2,\pi/2)$. The trace Hessian has entries weighted by divided differences of the first derivative, nonnegative there. This trace argument requires only ordinary scalar convexity. Each cap logarithm $-1/(1-u)$ is concave decreasing for $u<1$ and the positivity sets are convex. Further $\log j$ is concave there: it is one half the trace on $-i\,\operatorname{ad}X$ of $\log(\sin(t/2)/(t/2))$, whose second derivative is $1/t^2-1/(4\sin^2(t/2))\le0$ with its continuous value at zero. The same trace argument gives concavity. Extend by zero and apply the marginal inequality proved in [Torus section 3](torus.md#3-uniform-convexity-and-three-estimates) to the ordinary convolution. Thus $\Phi$ is even and log concave. Its positive set is convex.

Consequently $-\log w(e^X)$ has Hessian bounded below by $-C I$ throughout its positive set: the only possible negative contribution is the smooth $\log j(X)$ in (1). This conclusion is uniform up to the vanishing boundary. Also for each fixed $l$ and $0<\alpha<1$, on the chart,
$$
            |\nabla^l w(e^X)|\le C_{l,\alpha} w(e^X)^\alpha .
$$
This follows by differentiating one factor of the Euclidean convolution and using $|\nabla^l\varphi|\le C_{l,\alpha}\varphi^\alpha$ and Hölder with the other factor as measure. The chart factor $j$ stays bounded away from zero. In particular the bound (6) of Torus on weighted first and second log derivatives holds. All these facts pass to restriction along a linear subalgebra. There is no claim that the image of the nonabelian plaquette map is convex.

## 4. Any inherited torus

Let $T\subset G$ be a fixed compact connected torus with the restricted metric, period lattice $\mathcal L=\ker(\exp:\mathfrak t_T\to T)$. Choose the chart small enough that the intersection of the support with $T$ is in the exponential of $\mathfrak t_T\cap2B$ and the six face logarithms around a cube cannot sum to a nonzero element of $\mathcal L$. These conditions can always be included by shrinking the cap since $T$ is closed. No projection of $f$ onto $T$ is used. With $X$ the torus plaquette log divided by $g$, its reference potential is
$$
  U_g(X)=\frac{2}{g^2}\operatorname{Re}\operatorname{tr}_L(1-e^{gX})
                                      -\log w(e^{gX})
$$
up to an additive constant, using the restricted faithful trace. Shrink the chart once so the Wilson part has Hessian at least $3I/4$, using its value $I$ at zero for the metric of Regulator. The negative collar Hessian costs at most $Cg^2$. Thus for $g$ sufficiently small $U_g''\ge I/2$ on the convex positivity set.

The entire linear-probe estimate [Torus (2)](torus.md) and the flux bound (7) there now hold with this weight, with constants independent of the even side $N$. Here are the substitutions. The exact two-cochain space uses all torus directions with the inherited metric. Each sheet adds the harmonic value $n_{\mu\nu}/(gN^2)$ per plaquette with $n_{\mu\nu}\in\mathcal L$. The lifting and Haar argument of Torus works in any lattice basis, after which all norms are metric ones. The scaled harmonic squared norm is $\sum |n_{\mu\nu}|^2/g^2$. The even log-concave marginal argument of Torus applies to $\sum U_g-\tfrac14\|X\|^2$ by the proved lower bound. The local Hessian error bound (8) there follows from the weighted derivative bound above, the even Wilson expansion $U_{\rm Wilson}''=I+O(g^2|X|^2)$ and the same single-face disintegration. Thus the variance estimate and integration by parts give the same $O_j(g^2)\prod\|f_i\|$ moment comparison. Summing over the fixed full lattice $\mathcal L^6$ gives an exponentially small flux tail.

In particular one can multiply any sheet by **any phase of modulus at most one which is one on the zero sheet**, even depending on other independently integrated parameters with a probability law. The denominator changes relative to the zero sheet by $O(e^{-c/g^2})$. Every fixed polynomial of normalized linear probes has the same exponentially small change from the discarded sheets by (7) of Torus and the exponential moment inequality there. This proves the same four-space linear limit including the AP free torus gluino. The conclusion is uniform in the sheet phases. [Cartan phase](cartan_phase.md) applies it to the character produced by the heavy fermions. [Finite checks](check_wrapped_collar.py) test the nonabelian convolution formula, its Jacobian and the transfer to a subspace.
