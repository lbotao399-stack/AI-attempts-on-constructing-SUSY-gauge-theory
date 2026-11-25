# Complete twelve-mode source action at a prescribed native blocking depth

OpenAI Codex for Li Botao. Keep all hypotheses, Haar constraints, physical units, fixed cutoff and notation of the [conditioned physical-source calculation](conditioned_source_all_finite_depths.md). The conditional expectation below includes the full fluctuating gauge field and every fine fermion. Let $\xi$ be the twelve Grassmann sources for the physical kernel-detecting row $F$. One can also retain a finite list $G$ of bounded, locally smooth physical rows, with source coordinates $\eta$, whose restrictions to the twelve flat constant spinors vanish. Arbitrary additional compatible rows at the same root can be decomposed into rows of this type and linear combinations of $F$ by their flat restrictions, since $F$ is invertible on that kernel. Keep their actual joint source polynomial in these coordinates. In the original fine cell coordinates, including unitary dilation, put $\alpha=\sqrt a\,\ell^{-2}\int f$. This is the signed scalar of the flat kernel row.

Write $P_g(\xi,\eta)$ for the full conditional *unnormalized* source polynomial on the terminal gauge fiber $\exp(gv)$, in the left placement $\exp(\eta^T G\lambda+\xi^TF\lambda)$ and with the vacuum exponent $-\lambda^T C D\lambda/2$. Define $K_0=G_{\rm cell}(CD_{\rm cell,0})^+G_{\rm cell}^T$ from the flat physical pseudoinverse in fine cell units. Outside the kernel $D_{\rm cell,0}$ here is the full reconstructed Dirac operator, with all its modes. The compact-resolvent inverse on the orthogonal kernel complement exists at this fixed cutoff and period. Then, coefficientwise,
$$
 \lim_{g\downarrow0}\frac{P_g(\sqrt g\,\xi,\eta)}{P_g(0,0)}
 =e^{-\eta^TK_0\eta/2}\,
     \frac{\displaystyle\int d\zeta\,
                   e^{\,L(\zeta)+\alpha\xi^T\zeta}}
          {\displaystyle\int d\zeta\,e^{\,L(\zeta)}} ,               \tag{1}
$$
where $\zeta$ consists of the twelve real constant-spinor coordinates and the same Berezin orientation is used above and below. With $T_i$ the orthonormal Pauli generators and $d(M)=\gamma^\mu{\rm ad}(M_\mu)$ the actual constant-mode derivative,
$$
 L(\zeta)=-\tfrac12\zeta^T C d(M)\zeta
 +\frac{\nu}{8}\sum_{\substack{\mu\ {\rm coordinate\ axes}\\
                                i\ {\rm Pauli\ generators}}}
       [\zeta^T C\gamma^\mu{\rm ad}(T_i)\zeta]^2 ,
 \qquad M=\bar v/b,\qquad \nu=\sigma_b^2/V_c.                       \tag{2}
$$
This form includes the sign of the induced four-fermion exponent. The denominator in (1), in the orientation normalized by $\operatorname{Pf}C$, is the positive $4[\det(M^TM)+2\nu e_2(M^TM)+6\nu^2\operatorname{Tr}(M^TM)+24\nu^3]$.

**Derivation.** On the flat neighborhood identify the reconstructed bundle with its flat reference and split the twelve constant directions before performing their Berezin integral. Inverting only the complementary block gives a smooth nonzero prefactor, the actual reduced skew matrix on the twelve modes, and the effective source rows obtained by Schur complementation. The complementary Gaussian at the $\eta$ rows has negative Wick exponent in the stated placement. At the flat point its value is the first factor in (1). For a fine tangent $w$ with links in the true affine fiber, the reduced skew matrix at $g w$ equals $g C d(\bar w)+O_{N,b,v,w}(g^2)$. The $F$ row on the reduced modes equals $\alpha I+O_{N,b,v,w}(g)$ and the $G$ row on them is $O_{N,b,v,w}(g)$, since its flat restriction vanishes. Terms in the complementary Gaussian involving $\xi$ vanish under $\xi\mapsto\sqrt g\,\xi$.

Change the twelve remaining integration variables from $\lambda_0$ to $\zeta=\sqrt g\,\lambda_0$. Their Berezin measure contributes $g^6$. The $G$ contribution to the reduced linear source is $O_{N,b,v,w}(\sqrt g)$, and its $F$ contribution tends to $\alpha\xi^T\zeta$. The remaining integrand converges to the constant-mode Gaussian with matrix $Cd(\bar w)$. On the rescaled small chart the reduced matrix divided by $g$ is bounded by $C_{N,b,v}(1+\|w\|)$ by its first derivative. The $G$ restrictions divided by $\sqrt g$ have the same bound. The complementary inverses and effective $F$ rows remain bounded there. Every Berezin coefficient is therefore bounded by a fixed polynomial in $\|w\|$, to which the Gaussian domination proved for the true fiber applies. Outside this chart the gauge action gap absorbs $g^{-6}$ times the globally bounded unnormalized coefficients. Thus this is coefficientwise convergence of the original compact integrals, also when $d(\bar w)$ has a kernel.

Under the true limiting constrained Gaussian, the twelve real coordinates of $\bar w-M$ are independent with variance $\nu$. The twelve bilinears $\zeta^TC\gamma^\mu{\rm ad}(T_i)\zeta$ are even and commute. Integrating their Gaussian linear source gives exactly the positive quartic in (2). The flat primed Pfaffian, Haar density and constrained Gaussian normalization cancel in (1).

**A regular partial Berezin transform.** Transform only $\xi$ in $P_g(\sqrt g\,\xi,\eta)$ by the ordered kernel $\exp(\chi^T\xi)$, retaining the twelve dual Grassmann coordinates $\chi$ and the other physical sources $\eta$. Divide the resulting polynomial by its scalar coefficient at $\chi=\eta=0$. That coefficient is nonzero for all sufficiently small $g$ at fixed $N,b,v$, since the top $\xi$ coefficient in (1) saturates all twelve variables with $\alpha^{12}\ne0$. The transformed logarithm has the coefficientwise limit
$$
              L(\chi/\alpha)-\tfrac12\eta^TK_0\eta .                 \tag{3}
$$
Indeed the $\xi$ integral enforces $\alpha\zeta=\chi$, up to a scalar sign and determinant removed by the specified normalization. Grassmann logarithms are finite polynomials about a nonzero scalar coefficient. Thus all transformed connected coefficients above degree four converge to zero, and the complete four-fermion coefficient is fixed by the actual constrained physical gauge variance. For the alternative ordered Wick-minor source convention both source lists acquire the established common factor $i$. The inverse transform and inverse source dilation recover the original finite-cutoff polynomial. The ordered cold limit (3) does not supply estimates uniform in depth on logarithmic physical running.
