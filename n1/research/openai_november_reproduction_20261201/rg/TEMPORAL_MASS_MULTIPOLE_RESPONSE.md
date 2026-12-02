# Temporal multipoles in the actual compact-band Ward mass response

Use the original signed AP transfer \(X=X_m\), \(Z_m=\operatorname{Tr}_{\rm phys}(X^N)\), centered scalar slice \(H-\bar H\) and the complete compact-band external readers of [the original near-pole theorem](../ward/NEAR_POLE_CONNECTED_SCALAR_DENSITY_CONCENTRATION.md), in the same mass window. Freeze the transition-label filters at the base mass. At a scalar slot on one unmarked arc, write its actual normalized contribution as
\[
 F(s)=Z_m^{-1}\operatorname{Tr}\big[(H-\bar H)
 X^{a+s}Y_A X^bY_B^\dagger X^{c-s}\big],\qquad a+b+c=N.
\]
The original half-powers stay in \(a,c\), and \(a+s,c-s\) must be admitted for all stencil entries. This formula has the correct orientation of each fixed complete clover mark and does not move an inverse through the scalar \(H\).

For \(M(Y)=XYX^{-1}\), interpreted only as a compact spectral multiplier, moving \(s\) to \(s+1\) at fixed displayed base powers replaces **both** \(Y_A,Y_B^\dagger\) by \(M\) of themselves: multiplying the two inside conjugations cancels between the fixed powers. On the two commuting reader slots set \(U=M_A-I,V=M_B-I\). The \(r\)-th forward difference acts by \((U+V+UV)^r\). Each term has total increment order at least \(r\). On the respective restricted external labels every power \((M-I)^j\) gives the factor \((e^\xi-1)^j\) with \(|\xi|\le2\Lambda/N\), where \(\Lambda\) is the donor's fixed band parameter. Its pointwise norm is \(O_{\Lambda,j}(N^{-j})\); the same bound holds in Fourier \(L^1\) for the compact multiplier times any balancing factor from the donor. Indeed in the fixed variable \(y=N\xi/\Lambda\) the scaled function \(N^j(e^{\Lambda y/N}-1)^j f(y)e^{u\Lambda y/N}\) has uniformly bounded derivatives of any fixed finite order for \(|u|\le N+O(r)\).

Apply the donor's balanced Hilbert–Schmidt estimate for the centered scalar core and its original charge approximation for the scalar tail, term by term. The orientation-specific actual reflected norms \(G_A,G_B\) use the unchanged signed vacuum; the modular multipliers reduce their square-root factors by \(O_{\Lambda,r}(N^{-r})\) in total. The polynomial approximation and exponential scalar tail still give \(O_{\Lambda,r,K}(N^{-K})\) for every fixed \(K\). Thus, with \(V_s=N^3\),
\[
 |\Delta^r F(s)|\le C_{\Lambda,r} V_s \beta^{-1/12}N^{-r}\sqrt{G_AG_B}
       +O_{\Lambda,r,K}(N^{-K}).
\]
All \(r+1\) stencil slots must remain on one unmarked arc and avoid the union of complete physical marked leaves. If a centered Ward clock difference is taken as in the donor, require the same support condition for *both* displaced complete marks; its extra \(\sinh\xi\) factor buys another \(O(N^{-1})\).

For a finite profile \(a_s\) supported on this eligible stencil set (extend by zero), use the mass perturbation profile with coefficients \(b_s=\sum_{j=0}^r(-1)^{r-j}\binom{r}{j}a_{s-j}\). Exactly \(\sum_s b_s F(s)=\sum_s a_s\Delta^r F(s)\), with no boundary corrections. Its absolute response is bounded by \(\|a\|_1\) times the displayed bound. For \(r\ge1\) the profile has zero total mass, so the original scalar vacuum subtraction cancels even before the bound. This is the genuine inhomogeneous temporal multipole direction; it does not replace the uniform mass counterterm, differentiate a changing spectral projector, or bound the complete signed Ward ratio.
