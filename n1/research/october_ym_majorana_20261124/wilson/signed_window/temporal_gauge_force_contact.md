# The physical temporal gauge-force contact at arbitrary vanishing Wilson mass

OpenAI Codex for Li Botao. Take the original thermal adjoint Wilson–Majorana measure with $\beta=4\log N/K$ and any real bare $m_N\to0$. On an original temporal link $e$ let $S=\beta E$ be the gauge action. Differentiate its link argument on the unit-quaternion three-sphere with its original geodesic angle, equivalently along the three great circles $\exp(iu\sigma_i)h$. For $\omega_{\rm el}$ the true interacting electric thermal state and $j=0,1,2$ the local Fock color spin at its Gauss cut, one has exactly
$$
 \langle |\nabla_e S|^2\rangle
 =3\beta\sum_{p\,\mathrm{incident\ faces}}\langle q_p\rangle
       -4\,\omega_{\rm el}\!\left(j(j+1)\right).
 \tag{1}
$$
Here $q_p=\operatorname{tr}_{\bf2}U_p/2$. The six temporal faces in the sum keep their original centers and orientations. In particular
$$
 \langle |\nabla_e S|^2\rangle
 =18\beta-\tfrac{27}{2}
       -24[p_1(1-p_1)+p_2(1-p_2)]+o(1).
 \tag{2}
$$
The $p_i$ are the occupation probabilities of the two independent local color triplets in the reduced **free massless** six-mode canonical fiber, as in the [electric-cut color decomposition](temporal_staple_charge_response.md). In the [original force convention](physical_running_force.md) with generators $-i\sigma_i/2$, one has $F=-\nabla_e S/2$ and $\langle |F|^2\rangle=(9/2)\beta-27/8-6[p_1(1-p_1)+p_2(1-p_2)]+o(1)$. This gives the order-one term in the earlier physical force estimate, including at the negative pole subtraction.

**Group integration.** Freeze the exterior in the true local Gauss integral. Its gauge factor is $\exp(t x-6\beta)$ where $t$ is $\beta$ times the norm of the sum of the six original staples and $x=\operatorname{Re}(hQ^{-1})$ with $Q$ the polar staple; at $t=0$ use $t x=0$. The remaining local temporal dependence is the complete Fock color rotation $\rho(h)$; the adjacent transfer matrices may be kept in their original order. On the unit three-sphere $\Delta x=-3x$ and $|\nabla x|^2=1-x^2$. On each local spin summand $\Delta\rho_j=-4j(j+1)\rho_j$. Hence by Haar integration by parts
$$
 \int e^{tx}[t^2(1-x^2)-3tx]\rho_j(h)\,dh
 =\int (\Delta e^{tx})\rho_j(h)\,dh
 =-4j(j+1)\int e^{tx}\rho_j(h)\,dh.
$$
Inversion of the local rotation obeys the same Casimir identity. The gauge force has squared norm $t^2(1-x^2)$, and $tx=\beta\sum_{p\,\mathrm{incident\ faces}}q_p$. At a zero staple the Haar integral kills each nontrivial sector and the formula remains exact. This proves (1) in the original thermal trace and likewise between arbitrary exterior transfer insertions which leave this one-link Gauss integral untouched.

The [signed plaquette coefficient](physical_plaquette_coefficient.md) gives $\beta\langle1-q_p\rangle\to3/4$ on each temporal face. For the color term, cyclicity moves the finite local electric Casimir to the spatial slice by conjugation with the canonical Fock half-density, as for the singlet projector. The [canonical comparison](signed_slice_gluino_hierarchy.md) gives its reduced free value. Within triplet $i$, the occupations zero and three are singlets; the other two occupations have spin one and total probability $3p_i(1-p_i)$. The two triplets have independent reduced distributions with zero mean generator. Their Casimirs add in expectation, giving $6[p_1(1-p_1)+p_2(1-p_2)]$ and (2).

**Remote physical insertions.** As an electric operator, the insertion $|\nabla_e S|^2/\beta$ acts in the trace by
$$
 3\sum_{p\,\mathrm{incident\ faces}}
 \left[\frac{I'_{d_p}(\beta)}{I_{d_p}(\beta)}-\frac1\beta\right]
 -\frac4\beta j(j+1).
 \tag{3}
$$
Each $d_p$ is the electric representation dimension on the spatial bond of its temporal face. Differentiating its character multiplier $2I_{d_p}(\beta)/\beta$ inserts the fundamental trace $q_p$. This holds for incoming and outgoing orientations. All dimension multipliers commute with the local spin Casimir. The Bessel recurrence gives $I_d'=I_{d+1}+d I_d/\beta$, and $I_{d-1}\ge I_d\ge I_{d+1}$ for $d\ge1$. Thus the bracket differs from one by at most $(d+1)/\beta$. The [electric Casimir estimate](signed_electric_casimir_tail.md) gives $\omega_{\rm el}(d^2)\le C\beta$ and hence squared thermal error at most $C/\beta$ from $18I$ in (3).

For completeness the same one-bond estimate implies $\omega_{\rm el}(d^p)\le C_p\beta^{p-1}$ for every fixed integer $p\ge2$. To see this use (4) of that estimate at every integer $J\ge J_0=\lceil A_0\beta\rceil$, with an arbitrarily large inverse-power remainder. Multiply by $(1+J-J_0)^{p-2}$ and sum over $J$. The sum of the positive-part terms for one dimension label grows at least as a constant times $(j_{\rm bond}-J_0-2)_+^p$, where $j_{\rm bond}=(d-1)/2$. The probability terms are bounded by $C_p\beta\,\mathbb E(1+j_{\rm bond})^{p-1}$, and the remainder sum is bounded on choosing its power greater than $p+2$. Below $2J_0+4$ the $p$th moment costs $C_p\beta^{p-2}\mathbb E(1+j_{\rm bond})^2$. Induction from $p=2$ proves the claim. In particular the physical $p$th absolute moment of the error in (3) is at most $C_p/\beta$ for integers $p\ge2$.

In a fixed bounded word of remote physical transfer insertions suppose one empty gap adjacent to the tested cut is at least $\epsilon N$ for fixed $\epsilon>0$. Choose an integer $p\ge2$ with $1/p<\epsilon$. For the physical density matrix $\rho$ on the electric cut and its self-adjoint error $B$ in (3), the Araki–Lieb–Thirring trace inequality gives
$$
 \|\rho^{1/p}B\|_{S_p}^p
 =\operatorname{Tr}[(|B|\rho^{2/p}|B|)^{p/2}]
 \le\operatorname{Tr}(\rho |B|^p)\le C_p/\beta .
$$
Use finite spectral truncations of $B$ and then its proved moments; taking adjoints gives the right-sided bound too. The remaining thermal gaps have Schatten reciprocal exponents adding to $1-1/p$. Consequently insertion of the true $|\nabla_e S|^2/\beta$ in that word equals $18$ times its original normalized expectation up to $O_p(\beta^{-1/p})$ times the product of the other operator norms. In terms of the actual relative adjoint transporter $hQ^{-1}$,
$$
 \frac{|\nabla_e S|^2}{\beta}=
 \frac{3t^2}{4\beta}\left(1-\frac{\operatorname{tr}_{\bf3}\operatorname{Ad}(hQ^{-1})}{3}\right).
$$
Thus the force identity measures the quadratically staple-weighted adjoint displacement with no local charge projector. The literal attenuation coefficient of the partially integrated quadratic Wilson action involves its own Bessel ratio and the full axial variation contains the remaining fermionic vertices.
