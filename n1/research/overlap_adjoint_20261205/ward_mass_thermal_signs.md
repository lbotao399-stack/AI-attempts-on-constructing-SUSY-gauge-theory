# Strict finite-period signs in the massless overlap Ward residue

Issue #305. Li Botao, human operator. OpenAI Codex `/root/transfer_review`, derivation. For every $6\mid N$, $N\ge12$, the original centered $T_4$ reading $\tau_1$ and the clover reading $c_2$ satisfy
$$
 \lim_{g\downarrow0} c_2/g^2<0,\qquad
 \lim_{g\downarrow0} \tau_1/g^2>0 ,\qquad \beta=4/g^2 .
$$
These are assertions at fixed $N$ about the complete compact interacting law. The transferred pure-gauge central residue in [the Wilson calculation, §1, Eq. (4)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f93e673a00254e362fda297b2ba8ff8b993837d1/n1/research/cliff40_20261126/15/b08_running_domain/domain/sources/compact_ward_root.md) is used only to evaluate the fixed-period limits. Its open-index prefactor here is the smooth weighted overlap two-row minor. Its central value and the vacuum share the full nonzero thermal Pfaffian and the same collars. The finite ordered overlap contraction is $-D^{-1}C^{-1}$. For a clover source bivector $Q$, $C^{-1}Q^TC=-Q$. The overall sign multiplying $\operatorname{tr}(\Gamma P D^{-1}Q)$ in the overlap residue is therefore positive.

## Positive spectral measure of the actual free vector part

Fix a nonzero spatial momentum $k$ on the periodic grid and write $v_i=\sin k_i$, $d_i=2\sin(k_i/2)$, $h_i=\cos(k_i/2)$ for the three spatial directions. Put $a=\sum_i(1-\cos k_i)>0$, $q=(1+\sum_i v_i^2)^{1/2}$, and $z=\cos p$ for the temporal angle $p$. The vector part of $D^{-1}$ at spatial momentum $-k$ is
$$
 (-i\gamma_4\sin p+i\textstyle\sum_i v_i\gamma_i)F(z),\qquad
 F(z)=\frac{1}{\sqrt{a^2+q^2-2az}+a-z}.
$$
This follows by inverting $D=(1+(a-z+i\gamma_4\sin p-i\sum_i v_i\gamma_i)/\sqrt{a^2+q^2-2az})/2$. Its remaining scalar is the identity contact.

Set $u_*=(a^2+q^2)/(2a)\ge q$. With the square root positive to the left of the cut, the exact resolution is
$$
 F(z)=
 \mathbf 1_{a<q}\frac{q-a}{q}\frac1{q-z}
 +\frac1\pi\int_{u_*}^{\infty}
 \frac{\sqrt{2au-a^2-q^2}}{u^2-q^2}\frac{du}{u-z}.
$$
Indeed, the boundary value from above has imaginary part $\sqrt{2au-a^2-q^2}/(u^2-q^2)$. On the uncut sheet a zero of the denominator must satisfy $z^2=q^2$ and $z-a\ge0$ at a real solution. Only $z=q$, $a<q$ gives a pole, of coefficient $(q-a)/q$ in $(q-z)^{-1}$. If $a=q$, the threshold has an integrable inverse square-root singularity. Cauchy's integral about the cut, using $F(z)=-1/z+O(|z|^{-3/2})$ at infinity, gives the resolution, including unit total measure. For $k\ne0$ its measure is supported strictly above one. In the only case to check, $q=1$, every spatial angle is $0$ or $\pi$ and $a\ge2$, so the atom is absent and $u_*>1$.

For a spectral value $u=\cosh\omega>1$, the antiperiodic inverse time transform of $(u-\cos p)^{-1}$, at integer $0\le s\le N$, is
$$
 H_u(s)=\frac{e^{-\omega s}-e^{-\omega(N-s)}}
 {\sinh\omega(1+e^{-N\omega})}.
$$
This follows by the two signed geometric images of $e^{-\omega|s|}/\sinh\omega$. The transform of $-i\sin p/(u-\cos p)$ at $1\le s<N$ is
$$
 U_u(s)=\frac{H_u(s-1)-H_u(s+1)}2
       =\frac{e^{-\omega s}+e^{-\omega(N-s)}}{1+e^{-N\omega}} .
$$
Write $H(s),U(s)$ for their integrals against the displayed positive measure. On $0<s<N/2$, $H_u,U_u$ are positive. Their derivatives are respectively $-\omega(e^{-\omega s}+e^{-\omega(N-s)})/[\sinh\omega(1+e^{-N\omega})]$ and $-\omega(e^{-\omega s}-e^{-\omega(N-s)})/(1+e^{-N\omega})$, both negative. Comparing two time points before integrating gives strictly decreasing $H,U$. The separated vector kernel is $Y=\gamma_4 U+i\sum_i v_i\gamma_i H$.

## The full clover contractions

Choose oriented electric planes $E_i=(4,i)$ and magnetic planes $M_{mn}=(m,n)$, $m<n$. Reversing an orientation changes both its clover and its bivector sign. Write $u_b=1+a=\cosh\omega_b$. The periodic time transform of $(u_b-\cos p)^{-1}$ is
$$
 G(s)=\frac{e^{-\omega_b s}+e^{-\omega_b(N-s)}}
 {\sinh\omega_b(1-e^{-N\omega_b})},\qquad
 V(s)=\frac{G(s-1)-G(s+1)}2
 =\frac{e^{-\omega_b s}-e^{-\omega_b(N-s)}}{1-e^{-N\omega_b}} .
$$
Both are positive and strictly decreasing for $0<s<N/2$, by direct differentiation of the displayed expressions. The transform of $\sin p/(u_b-\cos p)$ is $iV(s)$.

Let $X$ be the color-traced time transform of the clover Gram matrix in the pinned Eq. (4). Its Fourier denominator is $2(u_b-z)$. The electric diagonal numerator before the color factor is $[(1+z)/2]h_i^2[2(1-z)+d_i^2]$. Dividing this quadratic by $u_b-z$ leaves a linear contact polynomial and its value at $z=u_b$ times $(u_b-z)^{-1}$. The contact has time support $0,1,N-1$. On the separated slices $2\le s\le N-2$ define the following real coefficients:
$$
 A=\frac{3(1+u_b)}4\sum_i h_i^2(2a-d_i^2),\qquad
 B=\frac32\sum_{m<n} h_m^2h_n^2(d_m^2+d_n^2),\qquad
 L=\frac32\sum_{m<n}(h_n^2v_m^2+h_m^2v_n^2).
$$
The exact electric and magnetic diagonal sums are $\sum_iX_{E_iE_i}=-A G$ and $\sum_{m<n}X_{M_{mn}M_{mn}}=B G$. Both cross directions have the same coefficient,
$$
 X_{E_iM_{mn}}=X_{M_{mn}E_i}
 =\frac{3i}{2}V h_i h_mh_n(d_m\delta_{in}-d_n\delta_{im}).
$$
The midpoint factor $\cos(p/2)2\sin(p/2)=\sin p$ gives this sign. Since $2a=\sum_i d_i^2$, all three real coefficients are nonnegative.

The source bivectors are $P_i=\gamma_4\gamma_i$, $Q_{mn}=\gamma_m\gamma_n$. The time-current sink uses $\gamma_i$ on $E_i$ and zero on magnetic planes. The Euclidean Clifford trace gives
$$
 \operatorname{tr}(\gamma_i\gamma_4 P_j)
 =\operatorname{tr}(\gamma_4P_i\gamma_4 P_j)=4\delta_{ij},
 \quad
 \operatorname{tr}(\gamma_4Q_{mn}\gamma_4 Q_{lr})
 =-4\delta_{(mn),(lr)}\quad(m<n,\ l<r).
$$
For the cross terms in the full $c_2$ trace,
$$
 \operatorname{tr}(\gamma_4P_i\gamma_j Q_{mn})
 =\operatorname{tr}(\gamma_4 Q_{mn}\gamma_jP_i)
 =4(\delta_{in}\delta_{jm}-\delta_{im}\delta_{jn}).
$$
The first cross trace is also $\operatorname{tr}(\gamma_i\gamma_jQ_{mn})$ for the time-current reading. Unlisted contractions vanish by parity of the temporal gamma index or the Clifford trace. After summing $j$, contraction of the cross projector with $v_j$ gives $v_m\delta_{in}-v_n\delta_{im}$. Summing over $i,m<n$ gives exactly $L$ after using $h_i d_i=v_i$. Multiplication by the $i$ from each of $Y$ and $X$ fixes the minus sign in each cross term.

Thus, before the spatial factor $N^{-3}$, the original overlap residue for $c_2$ and for the undifferenced $T_4$ first trace is, respectively,
$$
 -4[(A+B)G(s)U(s)+2L V(s) H(s)],\qquad
 -4[A G(s)U(s)+L V(s)H(s)].
$$
The second expression increases with $s$ on the separated half period whenever $A>0$ or $L>0$. For $k=(2\pi/N,0,0)$ both are strictly positive. Each other nonzero spatial momentum contributes with the same weak sign.

At $k=0$ the separated neutral inverse is $Y=\gamma_4$ for $1\le s<N$. For $2\le s\le N-2$, the missing zero Fourier mode and the constant commutator in the original compact residue give $X_{E_iE_i}=-2/N$, $X_{M_{mn}M_{mn}}=1/N$, and zero cross terms. The respective readings before the spatial factor are $-36/N$ and $-24/N$, so the latter contributes zero to its centered difference.

For every $6\mid N$, $N\ge12$, $2\le t-1<t<t+1<N/2$ at $t=N/3$. The negative $c_2$ residue survives the spatial sum. The positive difference of the $T_4$ readings divided by two is strict because the spatial momentum $(2\pi/N,0,0)$ occurs. At $N=6$ one current slice has $s=1$; its linear contact must be retained in a separate finite calculation.

## Scope

At each fixed period covered above both full interacting readings are nonzero at all sufficiently large real $\beta$. Their two undivided energy transforms are therefore nonzero entire functions. Counting the isolated zeros of both functions for each period excludes at most countably many positive $K_0$ under $\beta_N=4\log N/K_0$. Every other $K_0$ gives regular massless physical readings and $\mathfrak m_N(0)=0$ simultaneously at those periods, by the full interacting axial numerator identity. Nonvanishing on the running family does not assert that the weak-coupling signs persist on it, supply a quantitative absolute margin, or identify the renormalized output mass.
