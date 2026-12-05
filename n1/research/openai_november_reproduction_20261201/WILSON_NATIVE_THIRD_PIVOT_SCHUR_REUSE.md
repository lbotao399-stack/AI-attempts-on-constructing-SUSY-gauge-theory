# Native spectator Schur reuse for whole third Haar integration

At each fixed pair of degree-four interpolation nodes $(x,y)$ on the actual heavy Wilson third-pivot chain, reorder the native cofactor matrix so that old support is first and the two new clock-7 endpoint blocks are last. The exact native variables have dimensions $48+12$ and the third-link part enters in new columns:
\[
M(z)=\begin{pmatrix}
A & G_{az}\Delta(z)\\ C & I+G_{zz}\Delta(z)
\end{pmatrix}.
\]
The old matrix $A$, coupling $C$, and free kernel blocks are fixed across all choices of $z$ at this $(x,y)$. The only nonconstant last-column factor $\Delta(z)$ includes BOTH directed spin/color terms and both original orientations. Define $T=A^{-1}G_{az}$, $H=G_{zz}-CT$, $S=I+H\Delta$. Then $\det M=\det A\det S$. For physical marked source $J=(J_a,J_z)$ write $u=A^{-1}J_a$, $j=J_z-Cu$. Any original left reader has last columns $\ell_z^0\Delta$ and old row $\ell_a$. The exact native normalized numerator, before division by physical vacuum and including the original free subtraction, is a linear combination of $\det M$ and
\[
(\det M)\ell M^{-1}J
=\det A\left[\det S\,\ell_a u
 +(\ell_z^0-\ell_a T)\Delta\,\operatorname{adj}(S)j\right].
\]
The signed vacuum is simply $\det A\det S$ with the original overall normalization; no absolute conditioning denominator is introduced. The native bordered determinant formula gives the same expression wherever $A$ is invertible and defines its continuation on any other cell, without division by a signed physical row. Thus the original AP projection, both arcs, and original free contact are retained.

The two orientation blocks of $\Delta$ can be written $\Delta=U D(z)V$ with fixed $12\\times6$ and $6\\times12$ spin injection/projection matrices $U,V$ and $D(z)$ the two oriented $3\\times3$ adjoint color blocks. This uses only rank-one incoming spin projectors and does not divide by the rotation axis. Sylvester's determinant theorem and the push-through identity give
\[
\det S=\det S_6,\qquad
\Delta\operatorname{adj}(S)=U D(z)\operatorname{adj}(S_6)V,\qquad
S_6=I+V H U D(z).
\]
The polynomial identity follows first off the zero set of the determinant and then everywhere. One old 48-dimensional factorization and fixed extra right-hand sides per $(x,y)$ thus suffice; all 35 third-link nodes use exact 6-dimensional algebra. At worst use size 12 before implementing fixed spin compression. This changes cost from 42,875 independent size-60 eliminations to 1,225 size-48 factorizations with reused right-hand sides and cheap small-node updates. It is a constructive executable route, not yet a measured full third-Haar sign.

The three-link physical weight is not independent; condition on $y$, where the two wing tilted Haar variables $x,z$ have common vector $v_y=5e_0+y$. For a wing monomial of degree $k\\le4$, its unnormalized moment is $\\beta^{-k}\\partial_{v_{i_1}}\\cdots\\partial_{v_{i_k}} Z_4(\\beta|v|)$, $Z_4(s)=2I_1(s)/s$. These finite derivative tensors consist of metric contractions and powers of $v$. Multiply the two wing tensors (conditional only), integrate the $S^2$ directions of $y$ by exact moments, and retain the true one-dimensional $t=y_0$ integral. To mark $\\partial_\\beta$, differentiate each wing tensor and the retained $e^{4\\beta t}$ weight, keeping the additive conditional score $4t+2r\\ell(\\beta r)$ and original signed vacuum. This organizes the full angular replay without replacing either shared plaquette or averaging away the protected term.
