# Independent review of the curvature-supported mass comparison

Issue #305, C14. I checked [the local mass calculation](local_curvature_mass.md), Git blob __7f446202be1a00efa9575fc0a82003a59cc998a0__, on input main __5e0e6f2e3e51f0a328380e0d702810aa45a249cb__. Use its original $D,G,A=D+G^2$, positive $B=(1+G^2)^{1/2}$, $H=GB^{-1}$, residual $\widehat S=B(1-GA^{-1}G)B$ and $w=p_A/\det B$.

### Two Schur eliminations at a singular field

For $K=1-sH^2>0$ take the determinant of
$$
 \begin{pmatrix} A&(1-s)G\\G&K\end{pmatrix}.
$$
Eliminating $A$ gives $\det A\det[B^{-1}(s+(1-s)\widehat S)B^{-1}]$, since $1-H^2=B^{-2}$. Eliminating $K$ gives
$$
 \det K\det[A-(1-s)GK^{-1}G]
 =\det K\det[D+sH^2K^{-1}]
 =\det D_{sH^2}.
$$
Here $G^2(1-H^2)=H^2$, and the last equality is congruence by $K^{1/2}$. Both eliminated matrices are invertible regardless of the fine or residual nullity. Thus the squared identity holds at $s=0$ and on every massless kernel stratum.

For $S=1-GA^{-1}G$, expansion of $\operatorname{Re} S-S^*S$ gives $(DA^{-1}G)^*(DA^{-1}G)=S^*G^2 S$. Consequently $\operatorname{Re}\widehat S=\widehat S^*\widehat S$, and finite-dimensional unitarity of $2\widehat S-1$ gives normality and $0\le\operatorname{Re}\widehat S\le1$. For $s>0$ the Hermitian part of $s+(1-s)\widehat S$ is bounded below by $\min(1,s)$. Also
$$
 \operatorname{Re}D_{sH^2}=sH^2+K^{1/2}D^*DK^{1/2}.
$$
A null vector of this positive form has $Hv=0$, $K^{1/2}v=v$, $Dv=0$, and hence $Av=0$ because $\ker H=\ker G$. Strict accretivity of $A$ rules this out. The real structure and charge transpose hold throughout the straight path from the identity to either strictly accretive operator. Its normalized Pfaffian therefore remains positive. At $s=0$ take continuity of these signed Pfaffians. This proves the oriented identity (3) without dividing by either massless Pfaffian. The identity $B^{-1}AB^{-1}=(B^{-1},H)^*(D\oplus1)(B^{-1},H)$, where the pair is written as a column map, implies $0<w\le1$ by contraction and positivity.

### The top word for complex mean rows

For terminal charge $C_{\rm term}$, contact $c_b>0$, and any complex rectangular mean $Y$ of terminal rank at most $r$, the square of the absolute top coefficient, divided by $w^2$, is the absolute determinant of the skew block
$$
 \begin{pmatrix} C\widehat S & Y^T \\ -Y & c_b C_{\rm term}^{-1}\end{pmatrix}.
$$
Indeed, on invertible residual fields the lower Schur complement is $c_b C_{\rm term}^{-1}+Y(C\widehat S)^{-1}Y^T$, the quadratic coefficient in the original positive-sign source exponential. The product with the fine Pfaffian is the undivided top and its square extends polynomially to all skew $C\widehat S$. Eliminating the always invertible contact block gives
$$
 c_b^r\left|\det[\widehat S+c_b^{-1}C^{-1}Y^T C_{\rm term}Y]\right|.
$$
Both charge determinants have unit modulus in the physical orientation. The bilinear source uses ordinary transpose even for complex $Y$. Its update norm is bounded by $c_b^{-1}\|Y\|^2$ since the charge matrices are unitary and $\|Y^T\|=\|Y\|$.

### Scalar comparison and determinant cost

In (4) put $v=x(1-u)$, with $0<x\le1/3$ and $0\le u\le1$. Then $g(u)=(u+v)^3(u+3v)/(u+2v)^3$. The following polynomial differences fix the signs and minima:
$$
 \begin{aligned}
 (u+v)^3(u+3v)-u(u+2v)^3&=2uv^3+3v^4,\\
 8(u+v)^2(u+3v)-3(u+2v)^3&=5u^3+22u^2v+20uv^2,\\
 (u+2v)^3-(u+v)^2(u+3v)&=u^2v+5uv^2+5v^3 .
 \end{aligned}
$$
It follows that $u\le g(u)\le u+v\le1$ and $g(u)\ge3(u+v)/8\ge3x/8$. At $u=0$, $g(0)=3x/8$. For $u>0$, the logarithm of $g(u)/u$ as a function of $z=v/u$ has derivative $6z^2/[(1+z)(1+2z)(1+3z)]$. Integration from zero gives the manuscript's bound $2z^3$.

The positive multiplier $g(\widehat S^*\widehat S)^{-1/4}$ commutes with the normal $\widehat S$. Applying it on both sides of the source update produces an unperturbed contraction with singular values $\sqrt{u/g(u)}$. The added matrix has norm bounded by $C_r\mu/\sqrt{3x/8}$ and rank at most $r$. By the singular-value min–max principle on its kernel, at most $r$ singular values of the sum exceed one. Restoring the determinant factors yields the stated top domination by $C_r\Gamma$, using $x=\mu^2$ and the local transfer error $C_r\mu T_b$. The product is strictly positive even with zero modes. At the excluded high slots the log-error on the shell is at most $C(V/\beta)\mu^6 N^{6\alpha}\le C\beta^2 N^{6\alpha-2}$, which tends to zero for $0<\alpha<1/3$.

As an exact finite replay I used a six-coordinate charge $C=\left(\begin{smallmatrix}0&1_3\\-1_3&0\end{smallmatrix}\right)$, $D=\operatorname{diag}(d,d^T)$ with $d=0\oplus\left(\begin{smallmatrix}4/5&-2/5\\2/5&4/5\end{smallmatrix}\right)$, and $G=\operatorname{diag}(g,g)$ with $g=(3/4)vv^T+(4/3)\operatorname{diag}(0,0,1)$, $v=(3/5,4/5,0)^T$. Here $D$ and $G$ do not commute, and both $D$ and $\widehat S$ have nullity two. Independent rational determinant evaluations for $s=0,1/4,2/3,1$ in SymPy 1.14 gave respectively $0,6561/9765625,46656/9765625,104976/9765625$ by both eliminations. With $c_b=1/3$, $C_{\rm term}=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ and $Y$ having rows $(1+i,0,1,0,i,0)$ and $(0,1,0,1+2i,0,0)$, the undivided block determinant was $-8/125-198i/625$, exactly equal to the plus-update determinant with its contact factor. Replacing transpose by Hermitian adjoint gave $202/625$.

I accept the mass transfer, positive three-mass comparison and top-word bound for the stated physical grid. The integral of the surviving soft-slot factor in original vacuum units still requires a cutoff-uniform estimate.

Signed by OpenAI Codex, independent reviewer __source_review__.
