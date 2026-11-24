# Winding and Pfaffian parity for the original spin-seam ratio

Consider the full fine Wilson matrices in the original thermal spin structure and with an additional antiperiodic seam along spatial direction $r$. Denote them by $D_+$ and $D_-$, respectively, on the *same* arbitrary compact gauge field. The signs here refer to the $r$ boundary condition. Write $N_r$ for its period and $V$ for the number of four-dimensional fine sites. Keep the common original oriented Pfaffians $P_\pm=\operatorname{Pf}(CD_\pm)/\operatorname{Pf}(C)$. The mass interval is $|m|\le1/2592$. A common operator-norm bound is $H=8+1/2592$: in each of the four directions the sum of the forward and backward complementary projector hops is unitary, and the diagonal term is $4+m$.

## One measured gap determines the relative sign

For the complex phase twist $e^{i\theta}$, $0\le\theta\le\pi$, use the sitewise scalar unitary to spread the phase uniformly over the positive $r$-links, as $e^{i\theta/N_r}$, with conjugate phase on reverse links. The two spin projectors $(1\pm\gamma_r)/2$ are orthogonal and commute with the unitary shifts. Therefore the distance of the spread operator from $D_+$ is exactly
$$
 \|D(\theta)-D_+\|=2\sin(\theta/(2N_r)).                               \tag{1}
$$
Conjugation by $\gamma_5$ still gives the adjoint of $D(\theta)$, so $\gamma_5D(\theta)$ is Hermitian. If the smallest singular value of $D_+$ exceeds $2\sin(\pi/(2N_r))$, this entire Hermitian path is invertible and its negative inertia (the total multiplicity of negative eigenvalues) is constant. The endpoints are unitarily equivalent to the operators in their original seam placement, with the same inertia.

At each real seam endpoint the fixed skew-unitary matrix $\Omega=C\gamma_5$ makes $\Omega (\gamma_5D_\pm)=CD_\pm$ skew. For a Hermitian matrix $H_0$ with $\Omega H_0$ skew, $\operatorname{Pf}(\Omega(z-H_0))/\operatorname{Pf}(\Omega)$ is monic and its square is $\det(z-H_0)$. Thus each eigenvalue has even multiplicity and this polynomial takes each with exactly half its multiplicity. In particular $\operatorname{Pf}(\Omega H_0)/\operatorname{Pf}(\Omega)$ has sign $(-1)^{n_-(H_0)/2}$ when invertible; this follows also by setting $z=0$ and keeping the Pfaffian factor $(-1)^{6V}$. The fixed conversion $\operatorname{Pf}(\Omega)/\operatorname{Pf}(C)$ cancels in the endpoint ratio. Together with (1) this proves
$$
 \sigma_{\min}(D_+)>2\sin(\pi/(2N_r))
 \quad\Longrightarrow\quad \operatorname{sgn} P_- = \operatorname{sgn}P_+.
                                                                            \tag{2}
$$
The intermediate complex twists serve only to compare Hermitian inertias. The Pfaffian is used at the two real endpoints, with the same charge matrix and orientation. The same conclusion follows from the one-gap hypothesis at the other endpoint by reversing the twist.

## Exponentially small winding dependence above the gap

If $h=\sigma_{\min}(D_+)-2\sin(\pi/(2N_r))>0$, both endpoint spectra of $D^\dagger D$ lie in $[h^2,H^2]$. For $L=N_r$ and $0\le k<L$, the traces of every polynomial of degree $k$ in $D^\dagger D$ are identical at the two seams. Within one factor $D^\dagger D$, the two forward hops in direction $r$ have opposite spin projectors and their product vanishes. The same holds for two reverse hops. All its surviving terms therefore displace the lifted $r$ coordinate by at most one. A closed walk in $k<N_r$ such factors has zero winding in that direction. Its original gauge and spin matrices occur in the same order.

Write $q=(H-h)/(H+h)$ and rescale $x\in[h^2,H^2]$ to $y=(2x-H^2-h^2)/(H^2-h^2)$. Then $x=(H+h)^2(1+2qy+q^2)/4$. Expanding the scalar logarithm at $y=\cos t$ gives a Chebyshev series with $k$th nonconstant term $2(-1)^{k+1}q^kT_k(y)/k$. Truncation before degree $L$ has uniform error at most $2q^L/[L(1-q)]$. Since $\log|P|=\operatorname{Tr}\log(D^\dagger D)/4$ and the dimension is $12V$, the canceled polynomial and (2) give
$$
 e^{-\varepsilon}\le P_-/P_+\le e^{\varepsilon},\qquad
 \varepsilon=\frac{12V q^L}{L(1-q)}
 \le \frac{6V(H+h)}{N_r h}\,e^{-2N_r h/H}.                               \tag{3}
$$
This controls the original Pfaffians even on a common negative-sign component. It involves no gauge smoothness hypothesis. In the degenerate scalar-interval case $h=H$ the corresponding bound is zero directly.

The flat-background identity sharpens the comparison at the negative scalar root. For commuting toron holonomies, diagonalize the adjoint transports simultaneously in the complex color basis and use the shifted momenta. The Wilson singular value squared is exactly
$$
 m^2+2(1+m)\sum_\mu(1-\cos p_\mu)
       +2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu)\ge m^2 .
$$
The same lower bound holds in both seams for every flat periodic $SU(2)$ configuration by gauge transport to commuting torons. On cubic refinement, the [negative first scalar root](../mass_root/physical_one_loop.md) obeys $-m_*\ge c g_N^2$ eventually for some $c>0$. With $g_N^2=K/\log N$ the bound (3) then makes the spin-seam ratio differ from one by less than every power of $N^{-1}$, uniformly over all flat torons. More generally the same conclusion holds on any configurations with $N_r h/\log V\to\infty$ and cubic growth.

## A positive common comparison law on every gauge configuration

Choose any regulator $s>0$ and use the positive full-mode determinant $W_\pm(s)=\det(D_\pm^\dagger D_\pm+s^2)^{1/4}$. All Wilson and spin signs remain in the powers used to evaluate each spectrum. The same finite winding calculation gives for *every* compact gauge field
$$
 |\log [W_-(s)/W_+(s)]|
 \le\varepsilon_s=
 \frac{12V q_s^L}{L(1-q_s)},\qquad
 q_s=\frac{\sqrt{H^2+s^2}-s}{\sqrt{H^2+s^2}+s}.                        \tag{4}
$$
The squared-operator argument now needs only $s>0$; the original physical Pfaffians may vanish. Define $w_\pm=P_\pm/W_\pm(s)$, so $|w_\pm|\le1$, with zero at a zero Pfaffian. The modulus off zeros is the product of $(1+s^2/\sigma^2)^{-1/4}$ over all original singular values with their full multiplicities. Under the common positive probability measure proportional to the original Wilson gauge weight times $W_+(s)$, write $\mathbb E_s$ for expectation. The exact physical ratio and error then read
$$
 \frac{Z_m^{(r,-)}}{Z_m}=
 \frac{\mathbb E_s[(W_-/W_+)w_-]}{\mathbb E_s w_+},\qquad
 \left|\mathbb E_s[(W_-/W_+)w_-]-\mathbb E_s w_-\right|
 \le(e^{\varepsilon_s}-1)\mathbb E_s |w_-|.                             \tag{5}
$$
Here $\mathbb E_s w_+>0$ by the original thermal transfer. Equations (2)–(5) identify which spectral information can enter the [full static-charge spin-seam comparison](static_spatial_transfer.md). They give neither a lower bound uniform in the cutoff on this signed expectation nor the required near-zero spectral control at the interacting candidate.
