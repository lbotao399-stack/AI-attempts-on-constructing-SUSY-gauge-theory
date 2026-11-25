# A full unit strip for the original scalar filter

For the original cell average $\Pi$ and contact $1/6$ in [the scalar filter](../../../../gauge_block.md), $L_s(k)$ is holomorphic on an open neighborhood of $|\operatorname{Im}k_j|\le1$, with
$$
          |L_s(k)|\le 6+36(\sinh 1)^4 <76 .
$$
The Fourier coefficient at displacement $z\in\mathbb Z^4$ therefore satisfies $|(L_s)_z|\le76 e^{-|z|_1}$, where $|z|_1$ is the sum of its four axial distances.

On the centered unit cube with periodic functions let $D(k)=(-i\nabla+k)^2$. Define $B(k)v=\int e^{ik\cdot y}v(y)\,\mathrm dy$ and $C(k)t=e^{-ik\cdot y}t$ for complex $k$ and scalar $t$. On the periodic Fourier basis their product through $D(k)^{-1}$ gives exactly the original image sum $B(k)D(k)^{-1}C(k)$ wherever the inverse exists. In particular the scalar Schur complement gives
$$
       L_s(k)=6-36 B(k)[D(k)+6C(k)B(k)]^{-1}C(k).
$$
It suffices to prove invertibility of the bracket; the right side provides the continuation also through the entire complex zero-mode cone.

Write $k=x+i\eta$ with real $x,\eta$. Multiplication by $e^{ix\cdot y}$ gives the real-$x$ quasiperiodic boundary condition. In this representation the kinetic quadratic form has real part $\|\nabla v\|^2-|\eta|^2\|v\|^2$. Put $c(y)=\cosh(\eta\cdot y)$ and $s(y)=\sinh(\eta\cdot y)$. The real part of the rank-one term divided by six is $|\langle c,v\rangle|^2-|\langle s,v\rangle|^2$. Neumann Poincaré on the unit cube bounds the gradient square by $\pi^2(\|v\|^2-|\langle1,v\rangle|^2)$ from below. This holds for every $H^1$ function on the cube.

Set $a=\int c\ge1$ and $b^2=\|c-a\|^2$. In the orthonormal directions $1,(c-a)/b$ the resulting lower operator, before subtraction of $|\eta|^2$, has matrix
$$
  \begin{pmatrix}6a^2&6ab\\6ab&\pi^2+6b^2\end{pmatrix}.
$$
The direction $s$ is orthogonal to these and has eigenvalue $\pi^2-6\|s\|^2$; all remaining orthogonal directions have eigenvalue $\pi^2$. At $b=0$ omit the absent direction. For $|\eta_j|\le1$, writing $t=\eta\cdot y$ gives $|t|\le2$ and
$$
 \int t^4\le \frac4{80}+\frac{6\binom42}{12^2}=\frac3{10}.
$$
The Taylor series gives $\cosh t-1\le[(\cosh 2-1)/4]t^2<7t^2/10$. Thus $b^2\le\|c-1\|^2\le147/1000$. The first diagonal after subtracting $5I$ is positive and the determinant equals
$$
 (6a^2-5)(\pi^2-5)-30b^2\ge\pi^2-5-441/100>0 .
$$
Furthermore $\|s\|^2=[\prod_j (\sinh\eta_j)/\eta_j-1]/2\le[(\sinh1)^4-1]/2$, with the continuous value at zero. Hence $\pi^2-6\|s\|^2>5$. The simple numerical inequalities used here follow directly from $\pi>3.1$, $\cosh2<3.8$ and $\sinh1<1.18$, the last two by their positive Taylor series and a geometric remainder. This proves the lower operator exceeds $5I$. Since $|\eta|^2\le4$, the original real part bounds $\|v\|^2$.

Combining this estimate with the kinetic form plus its bounded perturbation gives coercivity also in $H^1$; equivalently the elliptic compact-resolvent operator and its adjoint both have $L^2$ lower bound one. Its $L^2$ inverse therefore has norm at most one and depends holomorphically on $k$. Each of $B,C$ has squared norm $\prod_j(\sinh\eta_j)/\eta_j\le(\sinh1)^4$. The Schur formula gives the stated bound, with periodicity inherited from its real-momentum identity. The contour shift by one in each momentum coordinate in the sign of its Fourier displacement then proves the coefficient bound.
