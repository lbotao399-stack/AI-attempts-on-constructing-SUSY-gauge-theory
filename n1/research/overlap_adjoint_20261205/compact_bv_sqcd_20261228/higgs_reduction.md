# Reduction to the stabilizer with charged matter

This is a large-field decoupling construction for the actual **sign kernel**, at arbitrary fixed coupling and cutoff. A chosen real vacuum can have a smaller compact gauge group and its own light charged matter. We derive the residual integral, its absolute normalization, all the orders of its boundary sources and the extra determinant left by the original Yukawa choice. The source statement is in [Higgs BV](higgs_reduction_bv.md).

There are two explicit choices in this construction. We select a large orbit by an onsite scalar pin. We also allow the Yukawa interaction to use less of the independent algebraic spinor in the large singular directions of the mass matrix. With this change the limiting regulator is the ordinary one of the smaller gauge theory. The unmodified coupling to the algebraic spinor gives the distinct answer in section 6. These are limits at the cutoff, with the size of the background in **lattice units** tending to infinity.

## 1. Data

Use [Regulator (1), (4), (7)–(8)](regulator.md) at fixed $g>0$, $y_+\ne0$, $y_-=\overline{y_+}$ and $\mathcal W=0$, on an even periodic box with the four AP cuts. Use probability Haar, normalized scalar measure $d^{2n}\phi/\pi^n$ and the stated increasing Berezin order. Let $W$ be any finite-dimensional real orthogonal module of a compact Lie group $G$, $E=W_{\mathbb C}$. Choose $0\ne w\in W$, with no genericity assumption. Define
$$
 \begin{gathered}
     H=G_w,\quad \mathfrak g=\mathfrak h\oplus\mathfrak m,\quad
     T=\mathfrak g w\subset W,\quad W'=T^\perp\subset W,\\
     L:\mathfrak m\to T,\quad L X=Xw,\qquad k=\dim T,\quad
                       d_w=|\det L| .
 \end{gathered}                                                       \tag{1}
$$
Orthogonal complements and group volumes use the regulator metrics, restricted to the subgroups. Use $d_w=1$ for $k=0$. The map $L$ is a real $H$-intertwining isomorphism. In particular both $T$ and $W'$ are $H$-stable. In general $H$ acts **nontrivially** on $W'$.

Keep the scalar hopping and full D potential. In place of $t\|\phi\|^2$ use
$$
                       t R^2 F(\phi/R),\qquad t>0,\quad R\to\infty,
                                                                    \tag{2}
$$
where $F$ is smooth, equals the squared distance to $Gw$ in a small fixed normal tube, is bounded below by a positive constant times this squared distance everywhere and has polynomially bounded derivatives. Such an invariant function is obtained by an invariant smooth cutoff inside the tube and using $1+\|\cdot\|^2$ outside. The radius can be chosen using the compact embedded real orbit in $E$. The pin is gauge invariant. It is an external scalar deformation and need not preserve an axial symmetry.

Use the full symmetric color matrix
$$
        M(\phi)=\begin{pmatrix}0&y_+Y^+\\ y_+(Y^+)^T&0\end{pmatrix},
        \qquad B(\phi)=f\left(\frac{M(\phi)^\dagger M(\phi)}
                                      {\sqrt{1+\|\phi\|^2}}\right).
$$
Here $f$ is smooth, real, between zero and one, identically one on $[0,1]$ and zero on $[2,\infty)$. On the combined principal and algebraic spinors $(\eta,\chi)$ replace just the column **in the Yukawa exponential** by
$$
       L_B=\eta+B_\Gamma\chi,\qquad
       B_\Gamma=P_+ B+P_-\overline B,\qquad
       \mathcal Y_B=\tfrac12 L_B^T C(P_+ M+P_-\overline M)L_B.      \tag{3}
$$
The free part is unchanged. This is a smooth site operation independent of $w,H,R$. It agrees with the original Yukawa on an open set at small fields. One can use smooth compactly supported extensions of $f$ to the real line for the spectral calculus. Fourier representation and differentiation of the exponentials of Hermitian matrices bound every fixed derivative of the matrix function by a fixed polynomial in the field size, also at repeated eigenvalues. Gauge covariance follows by orthogonal conjugation. The two off-diagonal mass blocks ensure $B$ preserves the gluino and matter slots separately. Unlike a constant replacement of the whole auxiliary column by zero, (3) will keep the auxiliary contact for the light sector. The field-dependent factor changes the finite chiral and SUSY variations, which must include its derivatives.

## 2. Statement

The residual theory is [Regulator](regulator.md) for **$H$ acting on $W'$**, with the restricted inner product, $g,y_\pm,t$ unchanged, the ordinary summed spinors, and the original plaquette function **restricted** to $H$. Denote its density and integral by $\rho_H,Z_H$. It uses the same sign-function prescription on the new adjoint and matter blocks. The cap is the restricted function, with its original normalization. There is no new convolution on $H$. On its support the needed gaps follow by restriction to real summands. Write $Z_R$ for the integral of (2)–(3), $V$ for the number of sites, and
$$
      C_{G,H}
        =\left(\frac{\operatorname{vol}H}{\operatorname{vol}G}\right)^3
                 \pi^k\left(\frac{\sqrt{2\pi}}{2g}\right)^k
                                                        |y_+|^{4k}.
                                                                    \tag{4}
$$
**Theorem.** At fixed data as above,
$$
       Z_R=C_{G,H}^{\,V}\big(Z_H+O(R^{-1})\big),\qquad
       Z_{R,\rm abs}=C_{G,H}^{\,V}\big(Z_{H,\rm abs}+O(R^{-1})\big).
                                                                    \tag{5}
$$
Absolute value here is after the complete fermion integral at fixed bosons. The residual signed integral can have zeros. The assertion on undivided integrals does not assume otherwise. Whenever $Z_H\ne0$, all sufficiently large $R$ give a nonzero $Z_R$. Normalized expectations of the light fields in the slice below tend to the corresponding $H$ expectations. This includes arbitrary ordered fermion and auxiliary words and polynomial scalar tests.

More precisely, after the changes of variables below the rescaled densities on the light and heavy boson coordinates, with the layer-free odd polynomial in the displayed rescaled odd coordinates, converge in every fixed smooth, polynomially weighted integral norm. The rate is $O(R^{-1})$ using the one-sided odd rescaling of section 4. One can restrict this assertion to a smooth cutoff on the chosen orbit and subgroup tubes with smaller tubes retained. The complementary contribution to original integrals with polynomially bounded insertions is smaller than any inverse power. Thus the light marginal has the same convergence, with its indicated derivatives. Results on the light field algebra use $H$-invariant tests or the residual gauge average. Section 5 gives the other factors of the joint limit.

## 3. Coordinates and the scalar action

At each site the nearest point of the orbit determines a frame in $G/H$. In that frame put
$$
           \phi_x=R w+u_x+i b_x/R,\qquad
                  u_x\in W'_{\mathbb C},\quad b_x\in T .
$$
Indeed a real normal vector to the orbit has real part perpendicular to $T$ and arbitrary imaginary part. Integrate the site frames by the induced probability measure on $G/H$. In these frames write a link near $H$ as
$$
                     U_e=\exp(X_e/R)\,h_e,\qquad
                                X_e\in\mathfrak m,\quad h_e\in H .    \tag{6}
$$
Choices of representatives act by ordinary $H$ changes of frame, with $X_e$ at the initial endpoint. One may use finitely many local sections and a partition of unity on the compact frame space. All reference measures, including the independent odd volumes, are invariant. The construction includes disconnected $H$ and finite orbits.

The density of the real spinless site variables in these frames is
$$
    \frac{d_w}{\pi^n}\,\frac{\operatorname{vol}G}{\operatorname{vol}H}
       \left(1+O\big(\|u\|/R+\|b\|/R^2\big)\right)du\,db .
$$
The $k$ orbit directions contribute $R^k d_w$ and the $k$ imaginary tangent components contribute $R^{-k}$. This is the Jacobian of the normal tube at the orbit and its smooth perturbation. The link density is
$$
    R^{-k}\frac{\operatorname{vol}H}{\operatorname{vol}G}
                           (1+O(\|X\|/R))\,dX\,dh
$$
by the normal exponential chart of $H$ with probability $dh$. The estimates with smooth derivatives follow from the same tube maps.

The scalar pin tends to $t\|u_x\|^2$. The link difference in the exponent is
$$
     U_e\phi_y-\phi_x
       =L X_e+h_e u_y-u_x+O\big(R^{-1}\operatorname{poly}(u,b,X)\big).
$$
The first two summands in $T$ and $W'_{\mathbb C}$, grouping $h_eu_y-u_x$ together, are orthogonal. For the moment map of Regulator one has
$$
      \mu_{\mathfrak h}(\phi_x)=\mu_{W'}(u_x),\qquad
      \mu_{\mathfrak m}(\phi_x)=2L^* b_x+\mu_{\mathfrak m}(u_x)
                     +O\big(R^{-1}\operatorname{poly}(u,b)\big).     \tag{7}
$$
The first equation is exact since $\mathfrak h$ kills $w$, preserves both summands and has zero moment on $i b_x$ alone. In the second, the derivative at $w$ on $i b$ is $2L^*b$, and there is no linear moment on $W'_{\mathbb C}$. This proves convergence of the bosonic action after retaining two types of independent Gaussian coordinates
$$
                   A_e=L X_e,\qquad
                   D_x=2L^* b_x+\mu_{\mathfrak m}(u_x).             \tag{8}
$$
In particular the unbroken D potential on the light charged matter is retained with coefficient $g^2/2$. Treating the entire moment as a constraint on $u$ would give a different theory.

## 4. Which fermions remain

On bounded slice sets $M(\phi)=R M(w)+O(1)$. The kernel of $M(w)$ is $\mathfrak h_{\mathbb C}\oplus W'_{\mathbb C}$ and its nonzero singular values are those of $|y_+| L$, each twice. It follows that
$$
                  B_\Gamma\ \longrightarrow\
                         \operatorname{pr}_{\mathfrak h\oplus W'}.  \tag{9}
$$
For details, $M(\phi)/R=M(w)+M(u)/R+M(i b)/R^2$. The cluster of nonzero eigenvalues of its squared norm matrix is separated from zero, and all small singular values are $O(\|u\|/R+\|b\|/R^2)$. The flat parts of $f$ in (3) therefore select exactly the small cluster on sets with $\|u\|,\|b\|\le R^\epsilon$ for sufficiently small fixed $\epsilon>0$ and large $R$. The projection has a fixed contour formula. In particular (9) differs from its limit by $O(R^{-1}\operatorname{poly}(u,b))$ with the same type of bound for every fixed derivative. When $k=0$ the small cluster is all the space and the assertion follows directly. No smooth global choice of singular vectors is needed.

Change odd coordinates from $\eta$ to $L_B$ at fixed $\chi$, with unit Berezinian. In the gluino $\mathfrak m$ slot alone put $L_{B,\lambda,\mathfrak m}=\ell/R$. This supplies $R^{4kV}$ in the integration. Keep the tangent matter coordinate $l=L_{B,\psi,T}$ without rescaling. On the other slots denote $L_B$ by $L'$. In the free exponent substitute $\eta=L_B-B_\Gamma\chi$ **before** taking the limit. Then
$$
        \eta_{\lambda,\mathfrak m}\to0,\qquad
        \eta_{\psi,T}\to l,\qquad
        \eta_{\rm light}\to L'-\chi_{\rm light}.
$$
The two heavy sets of $\chi$ have just the independent algebraic Gaussian. At $h\in H$ each sign kernel preserves its two real summands. Use the actual $H$ spinor hopping on each summand. In the Yukawa term the $\mathfrak h$ row of $Y(w)$ vanishes and the row at $u$ pairs only with $W'$. The limiting interaction is the ordinary light Yukawa plus
$$
          \sum_{x,\sigma} y_\sigma
           \sum_{a\in\mathfrak m,\,i\in T}
                  Y^\sigma_{ai}(w)\,\ell_{x,a}^TC P_\sigma l_{x,i}.
                                                                    \tag{10}
$$
Thus every component of $\ell$ has to be paired in (10) in a light-word integral. This exhausts every component of $l$, removing its kinetic exponential entirely. The coefficient of the saturated monomial is $(|y_+|^{4k}d_w^4)^V$ by the two chiral determinants. With $\ell,l$ grouped separately the reordering sign is $(-1)^{4kV(4kV-1)/2}=1$. The real pairings $Y^+(w)$ differ from the real orbit matrix by a phase and a transpose. The two conjugate chiralities cancel the phases. The extra $\chi$ integrations give one, with the stated even-volume orientation. The light exponent, including its independent $\chi$ variables, is precisely that of the residual theory. The argument is on undivided exterior polynomials throughout.

## 5. Domination, normalization and observables

Here are details justifying the error estimates beyond bounded coordinate patches. Write $a_x=\phi_x-Rw$ in the site frame and let $K_e=\|U_e\phi_y-\phi_x\|$. Outside any smaller site tube the pin has an exponential penalty in $R^2$, with a retained Gaussian in the distance and at most polynomial volume cost. If all sites are in the tube then
$$
 R\|U_e w-w\|\le K_e+\|a_x\|+\|a_y\|,\qquad
 2\|L^*b_x\|\le\|\mu(\phi_x)\|+C\|a_x\|^2 .
$$
The first estimate excludes the complement of the smaller link tubes up to exponentially small errors, since $H$ is exactly the stabilizer. Inside the tubes the left side controls $\|X_e\|$. The second is the exact linearization with quadratic remainder. Thus the positive scalar action controls a positive constant times
$$
                    \sum_x(\|u_x\|^2+\|b_x\|)
                                   +\sum_e\|X_e\|^2
$$
up to a fixed additive constant. All constants may depend on the fixed lattice and couplings. Polynomial factors in $R$ and in the transformed variables do not affect the rapid decay outside a ball of radius $R^\epsilon$. The finite exterior coefficients have such bounds by the smooth filter and by the sign gap on the closed gauge support. The same holds for their fixed derivatives using collars extended smoothly by zero. In taking differences of weighted link coefficients one can work with this global smooth extension, avoiding an assumption that a straight segment stays admissible.

Inside that ball all the Jacobian, action, filter and insertion differences have $O(R^{-1})$ bounds with fixed polynomial losses, also after a fixed number of derivatives. For the exponential difference use the integral mean value formula with convex combinations of the two real actions, each having the preceding lower bound. This gives the claimed weighted integral estimates and permits the independent Gaussian integrations. The absolute statement follows by $||a|-|b||\le|a-b|$, applied after the full odd integration.

At each site the $b$ integral is $(\sqrt{2\pi}/(2g))^k/d_w$ and each of the four $X$ integrals is $\pi^{k/2}/d_w$. The net $R$ power is $4k-4k=0$ and the net $d_w$ power is $1-1-4+4=0$. The scalar measure relative to the smaller theory contributes $\pi^{-k}$ and the group volumes give $(\operatorname{vol}H/\operatorname{vol}G)^3$. This proves (4)–(5). In addition to the light fields, the coordinates in (8) have independent normalized weights $e^{-\|A_e\|^2}$ and $e^{-g^2\|D_x\|^2/2}$. The shift in $D$ matters for observables.

A light word may use the $H$ link, the light scalar, principal fields and independent contacts in the moving frames. On the smaller tube these have literal definitions by normal projection. Any fixed smooth extension with polynomial growth and the appropriate frame average suffices outside. If the word instead uses the rescaled broken spinors, use (10) and keep the $l$ kinetic term, the two heavy algebraic Gaussians and the actual exterior order through the coefficient extraction. One must then allow saturation by the inserted word itself.

## 6. A control using the original vertex

Keep (2) and **set $B=1$** in (3). The same proof gives the residual density in (5) multiplied inside the $H$ integral by
$$
                         \operatorname{Pf}\big(C(1-D_{\mathfrak m}(h))\big)^2 .
                                                                    \tag{11}
$$
Indeed after saturation the heavy principal fields equal minus their algebraic partners, leaving $C(D-1)$ on $\mathfrak m$ and $T$. The two real modules are isometric by polar decomposition of (1). Their signs give (11), including at rank loss. This is the same effect as in [the unpinned small-mass formula (2)](higgs_limit.md). In general it cannot be absorbed into a number depending only on the lattice size. For example at flat holonomy the free symbol of $1-D$ vanishes when all sines vanish and the Wilson real part is positive. These are the fifteen other corners of the free zone. A charged component with holonomy $-1$ along every cut can attain these modes on even sides while the identity holonomy has none. The construction (3) removes (11) by changing the heavy column in the bare action. It makes no claim that the original vertex automatically decouples in this limit.

See [the finite checks](check_higgs_reduction.py), [the BV pushforward](higgs_reduction_bv.md) and [the residual theories and limits](higgs_reduction_limits.md).
