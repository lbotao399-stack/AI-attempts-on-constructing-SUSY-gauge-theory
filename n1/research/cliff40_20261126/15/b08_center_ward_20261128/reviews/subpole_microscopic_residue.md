# Sign and coefficient of the physical Ward quotient on growing subpole gaps

Issue 149, Wilson–Majorana B08.3.3. Independent calculation by OpenAI Codex for Li Botao, input `98aa66a`. Take the compatible tori, $g^2=K/\log N$ and $-b/\beta\le m\le0$ of the [original signed subpole theorem](subpole_projected_spectrum.md), with $0<b<b_{\rm pole}$ fixed. There exist $L_N\to\infty$, $L_N\le\sqrt N$, such that at every diverging integer separation $u\le L_N$, uniformly on this whole mass interval,

$$
 u^4\frac{P(u)}{\widehat\delta(u)}\longrightarrow\frac{21}{2},\qquad
 \frac{u\widehat\delta(u)}{2Z_N^2p_+(u)p_-(u)}\longrightarrow4,\qquad
 \frac{u^5P(u)}{2Z_N^2p_+(u)p_-(u)}\longrightarrow42.                 \tag{1}
$$

Here $p_\sigma=(c_2+\sigma c_1)/2$ is the positive complete spin norm. Both original two-history products are positive on these growing gaps for all sufficiently large cutoffs. The declared physical test uses the later separation $N/3$.

## The massless Wilson term in the two temporal spins

At fixed disjoint gap the divided physical plane matrix converges to the free massless Wilson–Maxwell matrix uniformly on the stated subpole interval. Use its positive-time pole at spatial photon momentum $k$, opposite gluino momentum, $r=|k|$ and $n=k/r$. Write $b_i=1-\cos k_i$, $B=\sum_{i\;{\rm spatial\ axes}}b_i$, $a=1+B$. The gluino pole has $2a\cosh E_{\rm f}=1+a^2+\sum_{i\;{\rm spatial\ axes}}\sin^2 k_i$. Its spin-diagonal coefficient is $w/\sinh E_{\rm f}$, where

$$
 w=a-\cosh E_{\rm f}=\frac{B^2+\sum_{i\;{\rm spatial\ axes}} b_i^2}{2a},\qquad
 \frac{w}{\sinh E_{\rm f}}
 =\frac{r^3}{8}\left(1+\sum_{i\;{\rm spatial\ axes}} n_i^4\right)+O(r^5).
 \tag{2}
$$

Indeed $b_i=k_i^2/2+O(r^4)$ and $\sinh E_{\rm f}=r+O(r^3)$ uniformly in direction. The photon energy $E_{\rm g}=r+O(r^3)$ as well.

Take a real transverse photon polarization. Its electric blade at the pole is real in its coefficients multiplying $\gamma_0\gamma_i$, and its magnetic blade has purely imaginary coefficients multiplying $\gamma_i\gamma_j$. This follows directly from the midpoint curl factors $2i\sin(q_\mu/2)\cos(q_\mu/2)\cos(q_\nu/2)$ of the four-leaf clover, with $q_0=iE_{\rm g}$ and transverse spatial potential. The longitudinal electric contact vanishes at the disjoint times. Let $A,B_{\rm mag}$ denote the respective squared real coefficient lengths at this momentum and polarization, and $C$ the real mixed trace with the projected pole, in common polarization units. Each pure blade times its adjoint is its squared length times the identity: the three spatial bivectors are quaternion units and the three temporal bivectors have the same anticommutator for this square. The electric blade flips temporal spin and the magnetic blade preserves it. Thus the two diagonal weights in spin $\sigma$ are exactly
$$
 A(1-\sigma w/\sinh E_{\rm f}),\qquad B_{\rm mag}(1+\sigma w/\sinh E_{\rm f}).
$$
Only the off-diagonal part of the pole contributes to the mixed trace. The terms distinguishing the two projections contain the trace of $\gamma_0$ times a product of four spatial Clifford matrices, which vanishes. Hence $C$ is identical in the two spins. At small $r$, $A,B_{\rm mag},C=r^2[1+O(r)]$ in the same units. For the mixed sign and common coefficient rotate the leading transverse direction and polarization to the axis-three, polarization-two [projected column identity](subpole_projected_spectrum.md#a-two-shell-calculation-in-each-projected-spin-space), whose magnetic/electric ratio tends to one in both spins. The finite clover multiplier and lattice-direction errors are uniform. In particular $B_{\rm mag}-A=O(r^3)$.

The full squared weight of $p_\sigma$ is consequently $A+B_{\rm mag}+2C+\sigma(w/\sinh E_{\rm f})(B_{\rm mag}-A)$ and that of the signed difference $F_\sigma=G_{\sigma,EE}-G_{\sigma,BB}$ is $A-B_{\rm mag}-\sigma(w/\sinh E_{\rm f})(A+B_{\rm mag})$ (with the sign included in the difference). Multiply by the common positive pole residues, phase space and $e^{-u(E_{\rm f}+E_{\rm g})}$. For $p_\sigma$ the radial density apart from the exponential is a positive common constant times $r^3[1+O(r)]dr$ after the angular average: $r^2dr$ from space, the photon residue $[1+O(r)]/(2r)$ and the regular massless gluino projector with residue $1/a$. A centered difference inserts $-\sinh(E_{\rm f}+E_{\rm g})=-2r+O(r^3)$.

## The sign at every fixed disjoint gap

For the exact lattice polarization let $v_i$ be its real spatial link components, $d_i=\sin k_i$ and $v'_i=\cos(k_i/2)v_i$. Use $\boldsymbol e=(\sinh E_{\rm g})v'$ and $\boldsymbol b=d\times v'$ for the three electric coefficients and the three magnetic pseudovector coefficients (with the signs of the preceding blades). The exact four-leaf multipliers give $A=|\boldsymbol e|^2$ and $B_{\rm mag}=|\boldsymbol b|^2$. The off-diagonal gluino projector gives the exact mixed weight
$$
 C=\frac{(d\times\boldsymbol e)\cdot\boldsymbol b}{\sinh E_{\rm f}}
   =\frac{\sinh E_{\rm g}}{\sinh E_{\rm f}}B_{\rm mag}\ge0 .
$$
This follows by the four-spatial-gamma trace in the replay below. Also $(\sinh E_{\rm g})^2-|d|^2=B^2+\sum_i b_i^2\ge0$, hence $A\ge B_{\rm mag}$ by the cross-product bound. For any fixed bare $m\ge0$ the coefficient $x=w/\sinh E_{\rm f}$ is between zero and one. Indeed $2aw=m(2+m+2B)+B^2+\sum_i b_i^2$, now with $a=1+m+B$, and $(\sinh E_{\rm f})^2-w^2=|d|^2$.

Use brackets for integration with the physical free phase-space and residue times the positive derivative multiplier $\sinh(E_{\rm f}+E_{\rm g})e^{-u(E_{\rm f}+E_{\rm g})}$. Write
$$
 U=\langle A+B_{\rm mag}+2C\rangle,\quad V=\langle A-B_{\rm mag}\rangle,
 \quad J=\langle x(A+B_{\rm mag})\rangle,\quad H=\langle x(A-B_{\rm mag})\rangle.
$$
The strict inequalities $U>V\ge0$ and $J>H\ge0$ follow on any open momentum patch with $B_{\rm mag}>0$ and $x>0$; $U>H$ as well. The two derivative ratios below satisfy
$$
 D_--D_+=\frac{2(JU-VH)}{U^2-H^2}>0 .
$$
Their sums with one are positive since the corresponding numerators after common denominator are $2\langle A(1\pm x)+C\rangle$. Both actual free Ward products are therefore strictly positive at **every gap for which $u-1,u,u+1$ are disjoint from contact**. The uniform fixed-gap convergence gives the same signs at each such fixed gap eventually on the unrestricted subpole strip. At any fixed $m>0$ in the massive transfer domain the [massive fixed-gap convergence](positive_endpoint_frequency.md#the-matching-lower-rate) gives the same conclusion.

## First surviving spin difference

For the free matrices put $D_\sigma=\partial F_\sigma/\partial p_\sigma$. Their common spin-independent numerator divided by the common leading denominator is $O(u^{-1})$. The relative difference of their denominators is $O(u^{-4})$, from $(w/\sinh E_{\rm f})(B_{\rm mag}-A)$. Thus the contribution of that common numerator to $D_--D_+$ is $O(u^{-5})$. In the spin-dependent piece the factor $2(A+B_{\rm mag})/(A+B_{\rm mag}+2C)$ tends to one. The normalized spherical mean of $(1+\sum_i n_i^4)/8$ equals $1/5$, since each $n_i$ is uniform on $[-1,1]$ under spherical probability. Rescaling the radial integrals gives

$$
 u\frac{-\partial p_\sigma}{p_\sigma}\to4,\qquad
 u^3(D_--D_+)\to
 \frac15\frac{7!}{2^3\,4!}=\frac{21}{4},\qquad
 D_\sigma=O(u^{-1}).
$$

In the middle formula the derivative-weighted radial density contributes $r^4$ and (2) supplies the three extra powers. The total energy is $2r+O(r^3)$, bounded below by $r$ in a fixed small ball. The complement has strictly positive total energy by the two pole dispersions. These facts justify all radial limits by dominated convergence after rescaling $r$ by $u$, including in the bounded angular remainders.

Let $R_\sigma=-\partial p_\sigma/p_\sigma$. The [original two-history identities](../physical_period/positive_mass_spin_order.md#original-two-spin-algebra) give
$$
 \frac{P}{Z_N^2p_+p_-}=R_+R_-(D_--D_+),\qquad
 \frac{\widehat\delta}{Z_N^2p_+p_-}=R_-(1+D_-)+R_+(1+D_+).
$$
Substitution proves the three constants in the free limit. At each fixed disjoint gap all divided-clover entries and both neighbors converge uniformly in the allowed mass by the [signed two-sheet proof](subpole_projected_spectrum.md#passing-the-band-to-the-physical-measure). The free quotient denominators are positive beyond a fixed gap by the preceding calculation. At each integer $l$ choose a cutoff threshold giving errors at most $1/l$ in the three scaled expressions at every such gap through $l$. Taking the thresholds increasing and at least $l^2$ proves (1). [Exact spin and radial moment replay](check_subpole_residue.py)

## The plane combination orthogonal to the full clover

Use the orthonormal source directions $(E+B)/\sqrt2$, $(E-B)/\sqrt2$ in that order and label their Gram entries $G_{11},G_{12},G_{22}$. On the same signed interval, in either spin projection and after slowing the common $L_N$ if needed,
$$
 \frac{u^2G_{12}}{G_{11}}\longrightarrow\frac12,\qquad
 \frac{u^4G_{22}}{G_{11}}\longrightarrow\frac{35}{64},\qquad
 \frac{u^4\lambda_{\min}(G_\sigma)}{\lambda_{\max}(G_\sigma)}
 \longrightarrow\frac{19}{64}
 \qquad(u\to\infty,\ u\le L_N).                                    \tag{3}
$$

At each free momentum and polarization let $a=(1-\sigma x)A$, $b=(1+\sigma x)B_{\rm mag}$, $c=C$ be the original electric, magnetic and mixed weights from the fixed-gap proof, $x=w/\sinh E_{\rm f}$. This paragraph uses $a,b$ only for those two weights. Since $1-x^2=|d|^2/(\sinh E_{\rm f})^2$ and $B_{\rm mag}=|d|^2|v'|^2-(d\cdot v')^2$, the exact projected determinant is
$$
 ab-c^2=\frac{(\sinh E_{\rm g})^2 B_{\rm mag}}{(\sinh E_{\rm f})^2}
                  (d\cdot v')^2 .
$$
Write $s_j=\sum_{i\;{\rm spatial\ axes}}n_i^j$, and $\alpha=(1+s_4)/4$. The exact difference $(\sinh E_{\rm g})^2-|d|^2=B^2+\sum_i b_i^2$ equals $\alpha r^4+O(r^6)$. The lattice transverse condition gives
$$
 d\cdot v'=-2\sum_{i\;{\rm spatial\ axes}} \sin^3(k_i/2)v_i
 =-\frac{r^3}{4}\sum_{i\;{\rm spatial\ axes}} n_i^3v_i+O(r^5).
$$
The ratio $c/a$ is $(1+\sigma x)(\sinh E_{\rm f})/(\sinh E_{\rm g})$ times $1-(d\cdot v')^2/(|d|^2|v'|^2)$. Thus $1-c/a=\alpha r^2/2+O(r^3)$. In these coefficients $v$ can be taken in the limiting transverse plane since its plane projection differs from the lattice one by $O(r^2)$. The rotated weights of the three entries are $(a+b+2c)/2$, $(a-b)/2$, $(a+b-2c)/2$. The first is $2r^2[1+O(r)]$. The third uses the exact identity $a+b-2c=a(1-c/a)^2+(ab-c^2)/a$. Dividing the second and third weights by the first gives respectively
$$
 \frac{\alpha r^2}{4}+O(r^3),\qquad
 r^4\left[\frac{\alpha^2}{16}
     +\frac{(\sum_{i\;{\rm spatial\ axes}}n_i^3v_i)^2}{64}\right]+O(r^5).
$$
For normalized sphere and polarization averages, $\langle s_4\rangle=3/5$, $\langle s_6\rangle=3/7$ and $\langle s_4^2\rangle=3/9+6/105=41/105$. In the last formula $\langle n_1^4 n_2^4\rangle=(3!!)^2/9!!=1/105$, by separating radius and angle in the standard three-dimensional Gaussian. The mean square of the transverse contraction in the last display is $(\langle s_6\rangle-\langle s_4^2\rangle)/2=2/105$, since the two polarizations sum to the plane projector. Also $\langle\alpha\rangle=2/5$ and $\langle\alpha^2\rangle=17/105$. For the leading $r^3e^{-2ur}$ density the scaled second and fourth radial moments are $5!/(3!2^2)=5$ and $7!/(3!2^4)=105/2$. Their products give $1/2$ and $35/64$ in (3); the normalized determinant subtracts $(1/2)^2$ and the larger eigenvalue divided by $G_{11}$ tends to one. Uniform fixed-gap convergence followed by the same diagonal choice as in (1) transfers these coefficients to the physical signed subpole family.

A further one-step loss $G_\sigma(u)-G_\sigma(u+1)$ inserts $1-e^{-(E_{\rm f}+E_{\rm g})}=2r+O(r^2)$. After scaling the second row and column by $u^2$ and dividing by the leading entry, the Gram and $u$ times its loss both have limits, respectively
$$
 \begin{pmatrix}1&1/2\\1/2&35/64\end{pmatrix},\qquad
 \begin{pmatrix}4&3\\3&35/8\end{pmatrix}.
$$
The three radial degrees give factors $4,6,8$ in this second matrix. Its generalized eigenvalues relative to the first are $6\pm\sqrt{140/19}$. The upper one is below $9$. Include these finitely many scaled quantities in the diagonal cutoff selection. The transfer moments are log-convex for every source direction, so, multiplying the consecutive ratios from $L_N$ onwards as in [the positive-mass extrapolation](positive_endpoint_quantitative_window.md#quantitative-lower-bound-and-spectral-width-at-physical-separation),
$$
 G_\sigma(t)\ge c g^2 L_N^{-8}\exp[-9(t-L_N)/L_N]I_2,
 \qquad L_N\le t\le\lfloor N/2\rfloor .
$$
This lower bound applies uniformly across the signed subpole strip and includes the original separation. The explicit stiffness power in the positive-mass proof uses a fixed positive inverse bound and has not been established for this strip.

## Bare mass that cancels the infinite-lattice Wilson–Maxwell residue

In the infinite-lattice free comparison itself let $m=\xi/u^4$ with $\xi$ in any fixed compact real interval. Keep the exact original numerator and determinant in this comparison. Uniformly on the interval,
$$
 u^4\frac{P^{(0)}(u,m)}{\widehat\delta^{(0)}(u,m)}
       =\xi+\frac{21}{2}+o(1),\qquad
 \frac{u\widehat\delta^{(0)}(u,m)}
 {2(Z^{(0)})^2p^{(0)}_+(u,m)p^{(0)}_-(u,m)}=4+o(1).                \tag{4}
$$
The superscript denotes the Wilson gluino and Maxwell clovers of the fixed-gap comparison, with the continuous spatial momentum integral above. For any $D>21/2$, the free quotient consequently has a regular zero in $[-D/u^4,0]$ for all sufficiently large $u$. Every such zero in this interval obeys $u^4m\to-21/2$.

The exact pole formulas give, with $a=1+m+B$,
$$
 w_m=m+\frac{B^2+\sum_{i\;{\rm spatial\ axes}} b_i^2-m^2}{2a},\qquad
 \sinh E_{\rm f}=\sqrt{|d|^2+w_m^2}.
$$
At fixed scaled radius $z=ur>0$, along any $\xi\to\xi_*$ as $u\to\infty$,
$$
 u^3\frac{w_m}{\sinh E_{\rm f}}
 \longrightarrow \frac{\xi_*}{z}+\frac{1+s_4}{8}z^3 .
$$
On a small ball $|d|\ge c r$, so the absolute left side is bounded by $C_D(1/z+z^3)$ for $|\xi|\le D$. The positive total energy is at least $cr$, while $u\sinh(E_{\rm f}+E_{\rm g})\le C_D(1+z)$ there. The free gluino residue apart from its projector is uniformly bounded as $a\to1$, and the photon contributes at most $C/r$. The two plane squares and their mixed weight are bounded by $Cr^2$, the latter using $|d|/\sinh E_{\rm f}\le1$ in the pole projector. Thus the singularity $1/z$ is integrable against the scaled radial $z^3 dz$ even before taking a centered difference; at large $z$ the uniform factor $e^{-cz}$ dominates. Outside the small ball the photon energy has a strict positive lower bound and the spin projector is bounded.

The normalized derivative-weighted radial density tends to $z^4e^{-2z}dz/\int_0^\infty y^4 e^{-2y}dy$. In the formula for $D_--D_+$ the spin-even difference $A-B_{\rm mag}$ is $O(r^4)$, while its spin-dependent analog has the additional factor $w_m/\sinh E_{\rm f}$. Their product after normalization is $o(u^{-3})$ by the same bounds. The leading spin-odd term now gives
$$
 u^3(D_--D_+)\longrightarrow
 \xi_*\frac{2\,3!}{4!}+\frac15\frac{7!}{2^3 4!}
 =\frac{\xi_*}{2}+\frac{21}{4}.
$$
The individual complete-current rates still have $uR_\sigma\to4$ and $D_\sigma\to0$. Substitution in the exact two-product identity proves (4), uniformly by compactness. Continuity in $m$, positive determinant and opposite endpoint signs on the chosen interval give the root claim. This calculation determines the mass response in the free infinite-lattice comparison. The preceding signed fixed-gap convergence does not control its $u^{-4}$ mass shift on the physical $N/3$ family.
