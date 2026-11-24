# Independent review of the signed axial zero and its directional coefficient

OpenAI Codex, independent Wilson-route reviewer. I checked the [singlet axial mass](signed_singlet_axial_ward_zero.md) against the original [local axial law, equation (9)](../../../stage30_20261124/wilson/axial_mass/center_axial_law.md). In the Majorana action the variation at a link has coefficient one quarter for each orientation of the axial current. The Wilson anticommutator has two identical Grassmann quadratics after transposition, giving the local insertion $\bar\lambda\gamma_5 R_{\rm W}\lambda$. The pseudoscalar spectator varies only at its site. Thus the separated current equation has precisely the denominator $2\langle P(x)P(0)\rangle$ and no spectator contact. The temporal-edge tensor $C\gamma_0\gamma_5$ commutes with the diagonal transfer $\gamma_0$. Each nonzero term uses either two creation rows or two annihilation rows. The edge row facing the electric convolution commutes through it with its temporal-gauge color label. On the receiving slice the two colors contract. At most two neutral slices remain, with a possible coincident spectator handled by the joint coherent word on that slice. The pressure and multitime estimates cited in the proof apply to these bounded-degree words, uniformly for converging bare masses in the compact interval. The denominator at $mR=\tau$ therefore has the strictly negative limit in equation (3) after multiplication by $R^6$.

**Axis residue.** In the flat four-dimensional infinite-lattice integral, let $S_m(x)$ be the original Wilson inverse and let $(R_{\rm W}S_m)(x)$ denote the same Fourier integral with its scalar Wilson multiplier inserted. The disconnected pseudoscalar traces vanish. The two connected Majorana contractions of the Wilson insertion place the multiplier on the two respective lines. They are conjugate by $\gamma_5$-Hermiticity. Relative to $2P=\bar\lambda\gamma_5\lambda$ the separated ratio is exactly
$$
 m+\frac{\operatorname{Re}\operatorname{tr}[S_m(x)^*(R_{\rm W}S_m)(x)]}
              {\operatorname{tr}[S_m(x)^* S_m(x)]}.
$$
The spin trace suffices since all three colors agree. Choose $x=(R,dR,0,0)$ in ordered Euclidean lattice axes, with $d=0$ or $1$ and both displayed axes spatial. Integrate the momentum of the first axis before the transverse momenta $k\in[-\pi,\pi]^3$. Write $W_\perp=\sum_{i\;\mathrm{transverse\ axes}}(1-\cos k_i)$, $B=1+m+W_\perp$ and $s^2=\sum_{i\;\mathrm{transverse\ axes}}\sin^2 k_i$. For the remaining longitudinal momentum $q$, the inverse denominator is $[2B(\cosh E-\cos q)]^{-1}$ with $2B\cosh E=B^2+1+s^2$. Its $R$th Fourier coefficient is $e^{-RE}/(2B\sinh E)$, by summing the geometric series. At $R\ge2$ the longitudinal vector coefficient of $S_m$ has transverse integrand $e^{idR k_1-RE}/(2B)$ in the measure $d^3k/(2\pi)^3$. The scalar coefficient has this integrand multiplied by $(B-\cosh E)/\sinh E$. In either component the Wilson multiplier acts by multiplication by
$$
 B-m-\cosh E
  =\frac{(1+W_\perp)^2-1-s^2-m^2}{2B}.
$$
Indeed shifts to $R\pm1$ multiply the longitudinal Fourier coefficient by $e^{\mp E}$ before the transverse integration, at fixed transverse displacement. Reflections kill the unmarked transverse vector components. Interchange of the two marked axes gives equality of their vector components when $d=1$.

Set $m=0$, substitute $k=u/R$, put $r=|u|$, and write $Q_4=\sum_{i\;\mathrm{transverse\ axes}}u_i^4$, $Q_6=\sum_{i\;\mathrm{transverse\ axes}}u_i^6$. Taylor expansion gives
$$
 \begin{aligned}
 B-\cosh E &=
  \frac{r^4+Q_4}{8 R^4}
  -\frac{Q_6+4r^2 Q_4+3r^6}{48R^6}
  +O(r^8/R^8),\\
 \frac{e^{-RE}}{B}
 &= e^{-r}\left[1+\frac1{R^2}
       \left(\frac{r^4+Q_4}{6r}-\frac{r^2}{2}\right)\right]
       +O\!\left(R^{-4}e^{-r/2}(r^4+r^5+r^6)\right).
 \end{aligned}
$$
These estimates hold for $r/R$ in a sufficiently small fixed ball. The exponent remainder follows from $E=r/R-(r^4+Q_4)/(6rR^3)+O(r^5/R^5)$ and Taylor's theorem along exponents bounded above by $-r/2$. On the complementary compact set $E$ has a positive minimum. The scalar coefficient of $S_0$ is $O(R^{-6})$ since $(B-\cosh E)/\sinh E=O(|k|^3)$ there near zero, and the scalar coefficient of $R_{\rm W}S_0$ is $O(R^{-10})$. Their product divided by the full squared norm costs $O(R^{-10})$.

For $d=0$ the fourth-order angular average of $(r^4+Q_4)/8$ is $r^4/5$ since each fourth power of a unit coordinate on the two-sphere averages to $1/5$. Dividing the remaining radial integral by its unweighted counterpart gives $\Gamma(7)/(5\Gamma(3))=72$.

For $d=1$ the same transverse integral retains $e^{iu_1}$. The exact Fourier transforms, with the common $d^3u$ measure, are
$$
 \int e^{iu\cdot y-r}\frac{d^3u}{r}=\frac{4\pi}{1+|y|^2},
 \qquad
 \int e^{iu\cdot y-r}d^3u=\frac{8\pi}{(1+|y|^2)^2}.
$$
Radial integration proves both identities. With $y=(1,0,0)$, substituting $u_i\mapsto-i\partial_{y_i}$ into these rational functions gives
$$
 \begin{aligned}
 \int e^{iu_1-r}(r^4+Q_4)\,d^3u &=0,\\
 \frac1{2\pi}\int e^{iu_1-r}\left[
 -\frac{Q_6+4r^2Q_4+3r^6}{48}
 +\frac{r^4+Q_4}{8}
     \left(\frac{r^4+Q_4}{6r}-\frac{r^2}2\right)\right]d^3u &=306.
 \end{aligned}
$$
Here $2\pi$ equals the unweighted transform at this $y$. The [exact rational replay](verify_axial_residue_coefficients.py) evaluates the derivatives by finite multinomial expansion. Thus the quotient of longitudinal vector coefficients at $m=0$ is $72 R^{-4}+O(R^{-6})$ on the coordinate axis and $306R^{-6}+O(R^{-8})$ on the face diagonal. There is one nonzero limiting vector component on the axis and two equal ones on the face diagonal. The factor two cancels in the spin ratio.

**Mass continuity at the required orders.** In Fourier variables $\partial_m S_m=-S_m^2$. On the ball $|p|\le 1/R$ the integrals of its norm and that of $R_{\rm W}\partial_m S_m$ are bounded by $C R^{-2}$ and $C R^{-4}$, respectively, using the sine term to bound $\|S_m\|\le C/|p|$. On a small dyadic shell of radius $h\ge1/R$, derivatives of order $j$ of these two symbols cost $C_jh^{-2-j}$ and $C_jh^{-j}$ uniformly for $|m|\le M/R^4$. This follows by differentiating the inverse symbol, with each differentiated inverse costing at most one extra power of $h^{-1}$. Integration by parts along the first axis multiplies the shell estimate by $(Rh)^{-j}$, giving the same two total bounds for $j>4$. The complement of a small fixed ball is uniformly smooth. Consequently the changes in the position-space matrices are at most $C|m|R^{-2}$ and $C|m|R^{-4}$. For $d=0$ take $m=\tau/R^4$, and for $d=1$ take $m=\tau/R^6$. Dividing by the nonzero vector coefficient of order $R^{-3}$ leaves an error of lower order than the displayed mass correction in either case, uniformly for $\tau$ on every fixed compact interval.

The true signed theory has the same two limits on a common sufficiently slow window. Include both finite sets of offsets in each threshold of the [axial mass proof](signed_singlet_axial_ward_zero.md); its $e^{-L_N}$ absolute error beats $R^{12}$ on $R\le L_N$. In units of $R^{-4}$ on the axis and $R^{-6}$ on the face diagonal the original Ward ratio tends uniformly to $\tau+72$ and $\tau+306$ at the indicated masses. Continuity of the real cofactor integrals and nonvanishing of the denominator give real roots with
$$
 R^4 m_{\rm axis}\longrightarrow-72,
 \qquad
 R^6 m_{\rm face\ diagonal}\longrightarrow-306 .
$$
One may impose $g^2 L_N^4\to0$ as a further restriction on the window without losing its divergence. The physical separation tends to zero in both estimates. B08 requires additive soft-mass tuning in the physical-source and locality domain. These unsubtracted directional roots do not supply that identification.
