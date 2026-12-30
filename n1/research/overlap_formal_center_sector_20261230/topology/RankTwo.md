# Review of the fixed-side asymptotic for the seven cuts

Issue #1655, OpenAI Codex flat-holonomy subagent. I derived `FlatAnchor.md` and independently checked the proposed extension to the large-$\beta$ integral. This is an AI mathematical check within the same batch. The argument below uses the same pinned four-AP regulator, global one-Majorana orientation and Wilson times convolution gauge weight as `FlatAnchor.md`. It assumes **fixed** even $N\ge2$, with $n=N^4$, $\beta\to+\infty$, mass exactly zero. There is a finite strictly positive constant $c_{B,N}$ such that for each exceptional rank-two cut
$$
 e^{-6n\beta}\,\beta^{9n/2+2}\,Z_{B,0}\longrightarrow c_{B,N}.
$$
For the other 28 rank-two labels the corresponding exponent is $9n/2$. Constants and neighborhoods here may depend on $N$.

## Normal coordinates

Keep the full $12n$-dimensional product of links. Choose the double-wrap sheet. Each flat field is gauge equivalent to one of finitely many flat seam assignments, since the nonwrapping transports on the cut-open cube have identity fundamental plaquettes and the remaining wraps are fixed up to signs and simultaneous conjugation by the anticommuting-pair argument of `FlatHaar.md`. The common stabilizer of two anticommuting wraps consists of the two central signs. A gauge stabilizer is determined by its value at one site. Thus each distinct compact orbit has dimension $3n$.

Here is a check that no flat directions are missing. Write a variation as $U_i(x,t)=\exp(t a_i(x))U_i(x,0)$ at a flat seam representative. Let $T_i$ act by forward translation followed by **adjoint only** transport and put $\nabla_i=T_i-1$. The $T_i$ commute. Differentiating the corrected oriented face at identity gives
$$
 a_i+T_i a_j-T_j a_i-a_j=\nabla_i a_j-\nabla_j a_i.
$$
In each common real color line some $T_l^N=-1$ because the Pauli wraps span the binary plane. Thus $\nabla_l$ is invertible there, with inverse $-\frac12\sum_{k=0}^{N-1}T_l^k$. If all face derivatives vanish, $a_j=\nabla_j\nabla_l^{-1}a_l$ on that line. This is an infinitesimal site gauge change up to the overall sign convention. Conversely every gauge tangent has vanishing corrected face derivative. Using spin signs in this computation would introduce a spurious periodic color.

Choose a complement to the orbit tangent and analytic local coordinates $(h,z)$ by acting with local site gauge parameters $h$ on the exponential of this complement $z$ about the flat field. The inverse function theorem applies, and the smooth Haar Jacobian is strictly positive. The slice dimension is $9n$. For $F_p=(-1)^{B_p}U_p$, $d=\max_p\|1-F_p\|$, one has $d\asymp_N|z|$ near the orbit by injectivity of the normal differential. In tree gauge the same count is $3(4n-(n-1))-3=9n$, since the residual simultaneous conjugation orbit has dimension three. In either description the gauge directions have volume of constant order. One must not charge them a Gaussian power of $\beta$.

## Order of the Pfaffian and the moving projector

At each exceptional flat seam representative, $P$ projects onto the four constant spin modes of the unique combined-periodic color, written $K$ after conjugation, and $Q=1-P$. Every signed unperturbed hop preserves these modes. Its first variation is an adjoint skew generator times that hop, so its $PP$ compression vanishes pointwise in color. The reverse-hop variation also has zero compression. Spin factors commute with $P$ and consequently $PX_1P=0$ for **every** link tangent. As $X_0P=-P$, $R_0P=P$, differentiating $R^2=X^*X$ and $VR=X$ gives $PR_1P=PV_1P=0$ and $PD_1P=0$. Here $V=2D-1$.

Use the fixed projector at the center of the slice. The Schur complement of $D_{QQ}$ is $O_N(|z|^2)$, since $D_{QQ}(0)$ is invertible and the constant cross blocks vanish. Its size is four, hence $\det D=O_N(|z|^8)$. The single oriented Pfaffian $p_0$ is nonnegative, satisfies $p_0^2=\det D$ and is analytic in a neighborhood of the flat field because the Hermitian Wilson kernel stays gapped there. It follows that
$$
 0\le p_0(z)\le C_N d^4,\qquad
 p_0(z)=P_4(z)+O_N(|z|^5)
$$
with a nonnegative homogeneous quartic $P_4$.

On the explicit two-rotation path of `FlatAnchor.md`, the coefficient of $t^2$ in the four-dimensional Schur complement of $D$ has least singular value at least $N/90$. The complement block at zero is invertible, so $\det D(t)$ has a nonzero leading term of order eight. Thus $p_0(t)/t^4$ has a strictly positive limit. For the image of this path in any such slice, $z(t)=t v+O_N(t^2)$. Exact gauge invariance of the full oriented Pfaffian along the path gives $P_4(v)>0$. This also proves $v\ne0$. The field-dependent change of gauge need not preserve $P$ at nonzero $t$. Applying invariance **before** reading off the leading coefficient avoids any derivative error from a moving projector. By continuity the lower bound holds throughout a ball of radius $c_N t$ centered at $t v$ in the slice for all sufficiently small $t>0$.

## Integration

For $SU(2)$, $\tfrac12\operatorname{Tr} F_p=1-\tfrac12\|1-F_p\|^2$. The cost $L=\tfrac12\sum_p\|1-F_p\|^2$ therefore occurs in the exponential with coefficient $-\beta$ after removing $e^{6n\beta}$. On each slice $L(z)=L_2(z)+O_N(|z|^3)$ with $L_2$ positive definite by the normal differential. The convolution product is smooth and strictly positive at the flat field. A finite smooth nonnegative partition of unity on a cover of the flat orbits reduces the integral to these coordinates plus an exponentially small remainder, by compactness and boundedness of the weight after removing the exponential. In each chart set $z=y/\sqrt\beta$. The volume contributes $\beta^{-9n/2}$, and $\beta^2p_0(y/\sqrt\beta)$ converges to $P_4(y)$ with the weighted integrand bounded by $C_N|y|^4 e^{-c_N|y|^2}$ over a bounded gauge chart. Dominated convergence gives a finite limit. It is positive by the open set on which the quartic is positive and the positive Haar density. On the noncut rank-two orbits $p_0(0)>0$ replaces the quartic and removes the $\beta^2$ rescaling.

## Leading coefficient and the mass crossover

Here are explicit normalizations for these limits. Give each $\mathfrak{su}(2)$ the inner product $-\operatorname{Tr}(ab)/2$ so that the fundamental chord agrees to first order with tangent length. The group is the round unit three-sphere, with volume $2\pi^2$. Write $w(1)$ for the original convolution at identity, **without** the Wilson exponential. On a fixed flat representative put
$$
 \Delta_A=\sum_i\nabla_i^*\nabla_i,\qquad
 \mathcal H=(\mathrm{curl}_A^*\mathrm{curl}_A)|_{\ker\nabla^*},\qquad
 \mathcal K_{B,N}=
 \frac{2(2\pi)^{9n/2}w(1)^{6n}}{(2\pi^2)^{3n}\det\Delta_A}.
$$
The first determinant is on $3n$ real adjoint site coordinates, with **no** spin signs. The positive normal Hessian $\mathcal H$ acts on $9n$ real coordinates. In the product round metric the normal space is $\ker\nabla^*$, and $L_2(z)=\langle z,\mathcal H z\rangle/2$ by the corrected face differential. The commuting translations have joint Fourier eigenvalues $\exp(i p_j)$ on each color. For a mode let $v_j=\exp(i p_j)-1$. The curl is exterior multiplication by $v$ and has squared norm operator $|v|^2$ on $v^\perp$. The vector $v$ is never zero. Thus $\det\mathcal H=(\det\Delta_A)^3$, as complexification leaves the determinant of the real operator unchanged.

Each rank-two label has exactly four flat gauge orbits. Indeed fix one anticommuting pair to $I,J$ by simultaneous conjugation, including its signs. The other two wraps are each fixed up to one central sign by their commutator bits. Both choices of either sign work because one realization exists and signs do not affect the relations. The remaining common centralizer is $\{\pm1\}$ and cannot alter those signs. A gauge change between seam assignments is constant on the connected open cube, so no additional identifications occur. All four orbits have the same adjoint links in these frames. Their local data also agree by the exact center change of variables on the two wrap cuts.

The differential of the site gauge orbit map has Gram operator $\Delta_A$ at identity. The induced metric pulled back to the site gauge group is left invariant by the isometric gauge action. The order-two stabilizer gives orbit volume $(2\pi^2)^n\sqrt{\det\Delta_A}/2$. In orthonormal normal coordinates, the volume at the zero section is the product of induced orbit volume and normal Lebesgue volume. Multiplying the four orbit contributions by $(2\pi^2)^{-4n}$ from probability Haar and $(2\pi)^{9n/2}/\sqrt{\det\mathcal H}$ from the normal Gaussian gives $\mathcal K_{B,N}$ after inserting the convolution factor.

Write $p_m^{\rm fl}$ for the original Pfaffian at one of these flat fields. In terms of the **spin times color** meshes in `FlatAnchor.md`, it is exactly
$$
 p_m^{\rm fl}=\prod_{c,p}\big[m^2+(1-m^2)s(p)^2\big].
$$
The four spin slots supply one such factor at each color momentum by the single-field orientation and singular-value formula. For a noncut label this gives the explicit strictly positive massless constant $\mathcal K_{B,N}p_0^{\rm fl}$. For a cut label $p_0^{\rm fl}=0$ and $[m^2]p_m^{\rm fl}$ is the product of the nonzero $s(p)^2$ factors, strictly positive.

Let $Y$ be a centered real normal vector of covariance $\mathcal H^{-1}$ on the slice, and set $A_{B,N}=\mathbb E P_4(Y)>0$ for a cut label and $A_{B,N}=0$ for a noncut. The quartic uses the metric normal slice. For **all** $0\le m\le1$, uniformly in $m$ at fixed $N$,
$$
 e^{-6n\beta}\beta^{9n/2} Z_{B,m}
 =\mathcal K_{B,N}\big(p_m^{\rm fl}+\beta^{-2} A_{B,N}\big)(1+o_N(1)).
$$
To see this, use the pinned spectral polynomial and four-sign A09 parity from `FlatAnchor.md`. Near each rank-two flat orbit the unsquared Pfaffian is even in mass. Its coefficients are analytic in the normal coordinates, so
$$
 p_m(z)=p_m^{\rm fl}+p_0(z)-p_0^{\rm fl}+O_N(m^2|z|).
$$
This error is uniform by finite degree. Integration of the last term costs $O_N(m^2/\sqrt\beta)$ after removing the common scale, by the Gaussian bound. On a cut, $p_m^{\rm fl}\ge c_N m^2$ and the quartic term integrates to $\beta^{-2}\mathcal K_{B,N} A_{B,N}+o_N(\beta^{-2})$. On a noncut, $p_m^{\rm fl}\ge p_0^{\rm fl}>0$ and $p_0(z)-p_0^{\rm fl}=O_N(|z|)$. The remaining scalar Laplace limit for the constant term is independent of mass. The exponentially small remainder outside the flat neighborhoods is uniform since $0\le p_m\le1$. These estimates prove the relative statement even when $m$ tends to zero.

In particular, on a cut the scale after removing $e^{6n\beta}\beta^{-9n/2}$ is $\Theta_N(m^2+\beta^{-2})$. For $\beta m\to\tau<\infty$ the coefficient after the extra $\beta^2$ rescaling is $\mathcal K_{B,N}(A_{B,N}+\tau^2[m^2]p_m^{\rm fl})$. The local bound $p_m\le C_N(m+d^2)^2$ also follows directly. The four-dimensional graph used for Schur reduction gives four singular values at most $C_N d^2$ for $D$, by the minimum principle. Each increases to at most $m+C_N d^2$ for $D_m$, and all other singular values are at most one. Conversely $p_m\ge p_0$ and $p_m\ge c_N m^2$ near the orbit by the complementary gap. None of these estimates replaces the exactly massless functional by its positive-mass value.

At exactly zero mass this establishes a relative $\beta^{-2}$ suppression for exceptional versus noncut rank-two labels at fixed side, with undivided zero-mode source insertions unchanged. No estimate uniform in the side or comparison on a physical trajectory follows. The proof is analytic and lies outside the Lean and finite symbolic checks.
