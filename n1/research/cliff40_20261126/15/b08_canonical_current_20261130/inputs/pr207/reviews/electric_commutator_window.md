# Separated electric commutator of the complete current with one plaquette

Take one spatial plaquette $p$, $f=\operatorname{tr}_2 U_p/2$, $V=N^3$, $3\mid N$, and $\beta=4\log N/K_0$ for fixed $K_0>0$. Let $Q_\alpha$ denote the full density-normalized first-order current expression defined below. For all sufficiently large original cutoffs and $0\le t\le N$, its local commutator has spectral selfcorrelation
$$
 \frac1{Z_N}\sum_{\alpha\ {\rm spinor\ outputs}}
 \|T^{t/2}[Q_\alpha,f]T^{(N-t)/2}\|_2^2\ \ge \begin{cases}
 c\beta^{-3}N^{-13\min(t,N-t)},& |m|\le 1/2592,\\
 c\beta^{-3}e^{-C\min(t,N-t)},&
 \max(-1/2592,-3g_N^2/25)\le m\le1/2592 .
 \end{cases}                                                               \tag{1}
$$
Here $g_N^2=4/\beta$, and the constants are uniform in the corresponding mass interval. The normalization is the original physical thermal trace of the two local insertions, with $Z_N=\operatorname{Tr}_{\rm phys}T^N$. By translation invariance it also equals the sum of these autocorrelations over all translates of $p$ divided by $V$. A single plaquette with an additional prefactor $1/V$ has the right side of (1) divided by $V$.

## Domain and placement of the commutator

Use $M_g=(vF_m^{\rm can})^{1/2}$ and $T=M_g K M_g$ in the potential-centered representation. Let $Q_\alpha$ be $M_g^{-1}$ on both sides of the original middle differential expression in [the current theorem, equation (5)](../../b08_complete_current_energy_20261128/integrated/complete_current_short_time_lower_bound.md). It acts on smooth physical Fock-valued functions. At fixed cutoff, $M_g^{\pm1}$ are smooth bounded multiplication operators and $K$ is a smoothing convolution. Hence $T$ maps the physical Hilbert space into smooth physical functions, and the original complete mark satisfies $T_{\chi_\alpha}=TQ_\alpha T$. On $\operatorname{Ran}T$ this implies the genuine operator equality $T^{-1}T_{\chi_\alpha}T^{-1}\psi=Q_\alpha\psi$: the middle output before the last inverse lies in the range of $T$ by this factorization.

A common core for the commutator is $M_g$ times the gauge-invariant finite Peter–Weyl polynomials with Fock coefficients. Such polynomials belong to the range of $K$, since all finite representation blocks have nonzero eigenvalues. The specified core therefore belongs to $\operatorname{Ran}T$, is dense, and is stable under $f$ since $M_g f=fM_g$ and multiplication by $f$ has finite representation degree. It approximates every smooth physical vector in the smooth topology by first multiplying by $M_g^{-1}$, then approximating by finite representation sums. This justifies using $[T^{-1}T_{\chi_\alpha}T^{-1},f]$ on the common core.

The magnetic source, the spatial weight, and the differentiated coefficients commute with $f$. For every original electric term $\{D,H\}$ with $H$ its full multiplication operator, $[\{D,H\},f]=2H(Df)$. Thus the calculation of [the physical faithfulness theorem, equation (5)](../../b08_complete_current_energy_20261128/integrated/sources/full_physical_chi_faithfulness.md) yields the bounded extension of the commutator,
$$
 [Q_\alpha,f]=\frac2\beta F^{-1/2}
 F\!\left[\sum_{\substack{x,i,j\\\text{sites, spatial directions, colors}}}
 (\gamma_0\gamma_i)_\alpha{}^\delta (D_i^j f)(x)\lambda_\delta^j(x)\right]F^{-1/2},
 \qquad F=F_m^{\rm can}.                                                    \tag{2}
$$
In this equation $D_i^j$ is the original outgoing-left plus incoming-right derivative. The corresponding actual two-step kernel is $T[Q_\alpha,f]T$, equivalently the original smooth outer factors sandwiching the commutator of the unnormalized middle expression with $f$. The whole-mark commutator instead equals $T[Q_\alpha,f]T+[T,f]Q_\alpha T+TQ_\alpha[T,f]$ on smooth functions. At separated times the transfer trace of the two-step kernel in (2) has the precise exponent $t$ in (1).

## Eight incidences and equal-time weight

Write a based plaquette holonomy as $u_0I+i\sum_{j\ {\rm colors}}u_j\sigma_j$, so $f=u_0$ and $\sum_j u_j^2=1-f^2$. At any one corner the two distinct incident directions each hit one link of $p$ once, by either the left derivative on the outgoing link or the right derivative on the incoming link. Inserting the generator $-i\sigma_j/2$ into the half trace gives a coefficient $\pm u_j/2$ in the transported corner color frame. For inverse occurrences the sign can reverse; the color norm is unchanged under the corner rotation. All other site/direction derivatives vanish. Therefore
$$
 \sum_{\substack{x,i,j\\\text{sites, spatial directions, colors}}}|(D_i^j f)(x)|^2
 =8(1-f^2)/4=2(1-f^2).                                                       \tag{3}
$$

The lower spin blocks of $\gamma_0\gamma_i$ are $i\sigma_i$ and the upper blocks are $-i\sigma_i$. In the notation of the [ordered magnetic calculation](ordered_magnetic_norm.md), let $h$ now denote the two full coefficient rows from the unscaled lower block $\sum_i i\sigma_i D_i^j f(x)$. With $A=h c$ and $B_r=F^{-1/2}A_rF^{1/2}$, the four entries in (2), after removing their common scalar $2/\beta$, are $(-B_2^\dagger,B_1^\dagger,B_1,B_2)$. The quaternionic spin contraction and the real, spin-independent Wilson inverse give
$$
 \sum_\alpha[Q_\alpha,f]^\dagger[Q_\alpha,f]
 =\frac8{\beta^2}\sum_{i\ {\rm spatial\ directions}}
      \langle D_i f,B_m^{-1}D_i f\rangle I.
$$
Here $D_i f$ is the original full spatial-color vector of these derivatives. Using (3) and the complete mass bound, the scalar lies between
$$
 \frac{16(1-f^2)}{(7+m)\beta^2}
 \quad\text{and}\quad
 \frac{16(1-f^2)}{(1+m)\beta^2}.                                          \tag{4}
$$
In the positive unmarked thermal state the [clover small-ball bound](magnetic_spectral_window.md) gives $\mathbb E_{\rm vac}\sum_j|F_{12}^j(x)|^2\ge c/\beta$. The original four-leaf sum and Cauchy–Schwarz give $\sum_j|F_{12}^j(x)|^2\le\sum_{p'\ {\rm leaves}}[1-(\operatorname{tr}_2 U_{p'}/2)^2]$. Spatial translation and cubic symmetry make the four terms have the same expectation as $1-f^2$ for the chosen plane. In the other direction $1-f^2\le 2(1-f)$ and the vacuum total spatial price is at most $CV/\beta$ by the [vacuum action estimate](ordered_magnetic_norm.md). Hence the spin-summed expectation of (4), denoted by $D_0$, satisfies $c_0/\beta^3\le D_0\le C_0/\beta^3$ uniformly over the full mass cap.

## Propagation

In $M_g^{-1}[Q_\alpha,f]M_g$, retain the two exact upper rows and replace $F^{-1}A F$ in the lower rows with $A/17$. Retain all signs and the factor $2/\beta$. Conjugate the comparison back by $M_g$ and call its four rows $\widetilde O_\alpha$. The pointwise calculation in [the full-cap window, equation (3)](magnetic_spectral_window.md) uses only the lower annihilation rows and the exact upper adjoints up to signs. It gives relative norm error at most $q=\sqrt{1-2591/(2592\cdot17)}<1$ in the original thermal norm. Each comparison coefficient is a finite sum of four-link words on the single chosen plaquette. The number of terms, including the eight incidences, is independent of $V$.

The polars and closed inverse domains are as in [equations (4)–(6) of the window proof](magnetic_spectral_window.md). On the entire signed mass cap its four-link representation bound gives $C(1+V)^4/\beta^2$ for the sum of the first inverse transfer moments of the comparisons. In the forest mass interval each real coefficient at a corner is a fixed multiple of a based leaf's color coordinate. Its kinematic positive-half norm has the adjacent-leaf trace representation with the two color frames joined by temporal adjoint transport. The absolute Pfaffian and one-plaquette price bound give $C/\beta$ for the squared norm before the factor $2/\beta$. The Casimir difference estimate gives the same bound for the negative half; all charged intermediate states remain. Applying [the forest estimate, equations (3)–(5)](forest_magnetic_propagation.md) separately to the finite corner terms bounds the total first inverse moment by $C/\beta^3$.

In the physical eigenbasis the moment just bounded is
$$
 Z_N^{-1}\sum_{\substack{\alpha,r,s\\\text{spin outputs and physical states}}}
 |(\widetilde O_\alpha)_{rs}|^2\lambda_s^N(\lambda_s/\lambda_r).
$$
The fraction of the original equal-time norm squared occupied by the comparison tail $\lambda_s/\lambda_r>R$ is at most this moment divided by $RD_0$. On the full cap take $R=N^{13}$; the upper bound then tends to zero as $C\beta/N$. In the forest take a fixed $R>1$ large enough to make the bound at most $(1-q)^2/4$. Eventually both bounds imply that the norm of the projected exact operator is at most $(1+q)\sqrt{D_0}/2$. The complementary region contributes at least $[1-(1+q)^2/4]D_0 R^{-t}$ to the separated word. The four rows in (2) occur in adjoint pairs up to sign. Reflection exchanges $t$ and $N-t$, proving (1).

This measures a commutator of the original electric current expression at two physical cuts. A lower estimate for the full current selfcorrelation itself still has to control the two placements of $f$ and the intervening transfer powers.

[Exact check](check_magnetic_windows.py) computes all eight color gradients for a noncommuting rational $SU(2)$ plaquette, including both inverse-link occurrences.
