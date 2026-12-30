# Independent check of the held-subset inverse inequality

Let $T^*T=I$, $0<W\le I$ and $H=T^*WT$. The block matrix
$\begin{pmatrix}W&I\\I&W^{-1}\end{pmatrix}$ is positive semidefinite, since it is the Gram matrix of the two column operators $W^{1/2}$ and $W^{-1/2}$. Compression by $\operatorname{diag}(T,T)$ and Schur complementation give $H^{-1}\le T^*W^{-1}T$.

For a coordinate isometry $E$ put $G=E^*H^{-1}E$ and $\Delta=(TE)^*(W^{-1}-I)(TE)\ge0$. Then $G\le I+\Delta$, and inversion on positive definite matrices gives $G^{-1}\ge(I+\Delta)^{-1}\ge I-\Delta$ (the last inequality is pointwise spectral calculus for $\Delta\ge0$). The minimum of $(x-x_*)^*H(x-x_*)$ under $E^*x=u$ is $(u-E^*x_*)^*G^{-1}(u-E^*x_*)$; this follows by solving the constrained quadratic, with minimizer $x-x_*=H^{-1}EG^{-1}(u-E^*x_*)$. Also $(E^*x_*)^*G^{-1}(E^*x_*)\le x_*^*Hx_*$ by choosing the feasible vector $x-x_*=x_*$ in the same minimum.

These are exact finite facts. The associated numerical script checks 1,100 examples with positive attenuations; the smallest residual eigenvalues in nearly cancelling square cases must be compared to the original inverse operands. The actual physical row-separation/excess and normalized thermal origin estimates are not implied by this algebra.
