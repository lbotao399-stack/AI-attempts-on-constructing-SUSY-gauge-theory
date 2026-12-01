# The complete four-leaf electric and magnetic clover square at a separated Ward insertion

Li Botao, human operator. OpenAI Codex, calculation. Wilson–Majorana B08/C14/E07, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107), input [a1393ac8][input]. Use the original signed vacuum, $\beta=4\log N$, $3\mid N$, $N\ge36$, and arbitrary $|m|\le1/2592$. Write each of the four equally oriented fundamental loops in the [physical clover][source] as $q-i\sigma_j w^j$, with $w$ its imaginary quaternion vector and the three color components measured in the Euclidean metric. For the coefficient of $\beta$ times the squared norm of the sum of these four vectors at a separated, color-traced root we obtain
$$
 C_4=3\int_{[-\pi,\pi]^4}
 (2+2\cos k_0)(2+2\cos k_i)\frac{y_0+y_i}{W}\,
                         \frac{d^4k}{(2\pi)^4},\qquad
 y_\mu=1-\cos k_\mu,\quad W=\sum_{\mu\;\mathrm{axes}}y_\mu .         \tag{1}
$$
This holds for the electric plane $(0,i)$ and by coordinate permutation for every spatial plane. With the original $F_{\mu\nu}=\sum_{p\;\mathrm{clover}}(U_p-U_p^{-1})/8$ and generators $-i\sigma_j/2$, the coefficient of $-2\beta\operatorname{tr}_{\bf2}F_{\mu\nu}^2$ is $C_4/4$ for each fixed plane. Indeed $F_{\mu\nu}=-i\sigma_j\sum_p w_p^j/4$ and $-2\operatorname{tr}_{\bf2}F^2=|\sum_p w_p|^2/4$. The different-time-slab terms in this scalar can be computed in the actual positive transfer without any sign assumption on individual Pfaffians.

## Integration in the middle time slice

Use temporal gauge across two adjacent empty time steps, keeping the thermal seam and residual Gauss projector outside their interiors. Denote their scalar product of Wilson kinetic kernels by $K$ at fixed end configurations; it acts as the identity on Fock space between the spatial factors. The middle multiplication is $A=e^{-\beta E_s}F(U,m)$, where $E_s$ sums the spatial plaquette defects and $F$ is the full canonical Fock density. In the past and future slabs, respectively, let $B_p,B_f$ be the sums of the two $(0,i)$-oriented quaternion vectors at the root. In the [two-leaf calculation](distinct_electric_clover.md) each includes the reversal of the incoming outward plaquette. Choose one color unit imaginary quaternion $n$ and differentiate in $s$ at zero under the middle-slice change
$$
 U_{x,i}\mapsto e^{sn}U_{x,i},\qquad U_{x-i,i}\mapsto U_{x-i,i}e^{sn}.
$$
Here $x-i$ denotes the neighboring spatial site one step before $x$ on axis $i$. This is a Haar-measure-preserving one-parameter group. Denote its generator by $D_n$. At the past faces the variation of their real parts is minus their imaginary component in direction $n$ and at the future faces it is plus that component; cyclicity of the scalar quaternion part handles right multiplication. The second derivative is minus each original real part. Hence
$$
 D_n\log K=\beta n\cdot(B_f-B_p),\qquad
 D_n^2\log K=-\beta\sum_{p\;\mathrm{four\ temporal\ leaves}}q_p .
$$
At fixed outer ends the matrix identity $\int A D_n^2K\,dU=\int K D_n^2 A\,dU$ is two Haar integrations by parts on the middle slice. No external current is incident there. Sum over the three coordinate color units to restore gauge covariance before restricting to the physical space. It follows that a physical insertion of $\beta|B_f-B_p|^2$ has exactly the sum of the four $3q_p$ insertions and the following relative middle-slice insertion in its spatial frame:
$$
  \frac1\beta A^{-1/2}\left(\sum_{n\;\mathrm{color\ axes}}D_n^2 A\right)A^{-1/2}.
                                                                    \tag{2}
$$
It multiplies the original neighboring heat factors in their actual order. Both integrations by parts precede any polar change of frame. The identity holds against arbitrary outer kernels with the stated empty middle slice, including the spatially summed currents. After the angular sum the common-root trace is gauge invariant.

Expand (2) at one color. Its two scalar terms are $\beta(D_n E_s)^2-D_n^2 E_s$. Its two matrix terms are
$$
 -2(D_n E_s) F^{-1/2}(D_n F)F^{-1/2}
       +\beta^{-1}F^{-1/2}(D_n^2 F)F^{-1/2}.                          \tag{3}
$$
Both relative Fock derivatives here have uniformly bounded operator norm. To see the second-derivative assertion write $F=LL^\dagger$ with $L$ the canonical ordered annihilation-pair, determinant and occupation product of the [fixed-mass Fock comparison][fock]. Its one-particle occupation matrix lies between $1+m$ and $7+m$. The first two variations of it and of the original pair matrix have uniformly bounded trace norm because only two links change. Differentiating the inverse-square-root resolvent twice introduces $2Gb'Gb'G-Gb''G$, where $G=(b+sI)^{-1}$ for occupation matrix $b$ and resolvent parameter $s>0$. The gap gives integrable trace-norm bounds in that formula. The scalar determinant derivatives use $\operatorname{Tr}(b^{-1}b''-b^{-1}b'b^{-1}b')$. In $L^{-1}D_nL$ the derivative of the exponential of pure annihilation pairs commutes with its exponent and is conjugated through uniformly bounded one-particle occupation powers. Its differentiated pair and one-body coefficients retain bounded trace norms, which bound their Fock operator norms. Thus $L^{-1}D_nL$ and $D_n(L^{-1}D_nL)$ are uniformly bounded. Writing $\Omega=L^{-1}D_nL$, the ordered second derivative is
$$
 L^{-1}(D_n^2 F)L^{-\dagger}=D_n\Omega+\Omega^2+
 (D_n\Omega+\Omega^2)^\dagger+2\Omega\Omega^\dagger .
$$
The fiber polar unitary transfers its norm bound to the sandwich in (3). In (3) the second term costs $C/\beta$ and the first costs $C/\sqrt\beta$ in the spatially averaged, guarded history reading: its averaged fiber norm is at most a constant times the square root of the mean of $(D_n E_s)^2$. The square root of that mean has thermal $L^p$ norm at most $C_p/\sqrt\beta$, by the [spatial slab moments](electric_slab_moments.md) and the squared-chord inequality. The color contraction is performed on the full Fock fiber.

## The spatial terms and the two time slabs

Let $a$ be the spatial link one-cochain equal to one on these two consecutive positive links in the middle slice and zero elsewhere. Let $h$ and $e$ denote respectively the spatial and temporal face parts of its ordinary four-dimensional lattice curl, with the same orientation as the Maxwell projection $\Pi$. Each of the two links meets four spatial plaquettes; no spatial plaquette contains both of them. Thus $h$ has eight entries of magnitude one, while $e$ has four. For the sum over $n$, $D_n^2 E_s$ contributes three times the sum of the eight $q$'s. Its scalar limit is 24. The spatial gradient $D_n E_s$ is precisely the signed sum of the corresponding eight rooted spatial quaternion components in direction $n$; its sign in each face follows the oriented edge incidence. These rooted faces are based at the changed edge endpoint $x$, or transported there within the fixed plaquette. In the flat chart their signs give $h$. By the [full-cap spatial Maxwell law and one-face uniform integrability](endpoint_maxwell_ward.md), the spatially averaged $\beta\sum_n(D_n E_s)^2$ reads $3h^T\Pi h$ in a separated history. In detail the one-copy square is bounded by a constant times the sum of the eight $\beta(1-q)$ defects. Their uniform integrability permits fixed-block truncation. The translated Gaussian block means concentrate because the projection rows are square summable. The all-orders slab estimate and interpolation then give convergence of the spatial average in every fixed $L^p$. The averaged eight $q$'s tend to eight by the same spatial moment estimate. Each temporal $q_p$ in the other term of (2) has relative electric reading tending to one by the [one-link $Q_\ell$ estimate](physical_current_root_contact.md), including either of these neighboring time steps.

Consequently (2) gives the scalar coefficient $12-24+3h^T\Pi h$ for the difference square. Since $e+h$ is an exact curl, $(I-\Pi)e=-(I-\Pi)h$, and since $\|e\|^2=4$, $\|h\|^2=8$, this coefficient equals $3e^T\Pi e$. The temporal Fourier multiplier for the difference is $(1-e^{ik_0})(1+e^{ik_i})$ up to an overall phase. Thus
$$
 C_\Delta=3\int (2-2\cos k_0)(2+2\cos k_i)\frac{y_0+y_i}{W}
                       \frac{d^4k}{(2\pi)^4}
$$
is its coefficient. The two individual squares $\beta|B_f|^2,\beta|B_p|^2$ each read $12b$ with $b=\int y_1 y_2/W\,d^4k/(2\pi)^4$ by the [one-slab theorem](distinct_electric_clover.md). The exact relation $|B_f+B_p|^2=2|B_f|^2+2|B_p|^2-|B_f-B_p|^2$ therefore gives $C_4=48b-C_\Delta$, equal to (1). The full four-leaf magnetic curvature is a one-slice spatial observable. Its four oriented, root-transported face vectors have the spatially permuted version of (1) by that slice law, the same one-face uniform integrability and translated-block argument. This establishes the electric/magnetic equality on the original signed thermal histories.

All spatial root averages above are exact for the two translation-invariant outer histories, with both source sheets summed. The [weighted Schatten and clock argument](physical_current_root_contact.md) applies term by term to the right side of (2) and to the two one-slab squares. The two outer currents have fixed macroscopic guards from the whole two-step insertion. Keep the two native kinetic kernels fixed and vary only the remote heat powers. Moving a clock in the same smaller complex disk then preserves the guards and the exact middle-slice identity. Cauchy's estimate transfers the replacement to the centered Ward columns. For example, putting the *physical* insertion $-2\operatorname{tr}_{\bf2}F_{0i}^2$ in just one history of the native numerator, denote the resulting undivided determinant by $P_N^{[F]}$. Then
$$
 \sup_{|m|\le1/2592}\frac{N^2\beta^2}{Z_m^2}
    \left|\beta P_N^{[F]}-\frac{C_4}{4}P_N\right|\longrightarrow0 .  \tag{4}
$$
The same limit holds in the other history and for any spatial plane. For the denominator replace $N^2$ by $N$ and use its own ordered pair of columns. This is a separated insertion of the color-traced scalar. A contraction of the two curvatures with gluino pins at the root, or a lower bound on the original undivided Ward determinant, requires further estimates.

## A rational enclosure

Set $x_\mu=\cos k_\mu$, $P=(x_0+x_1+x_2+x_3)/4$. Then the integrand of $C_\Delta$ is $3(1-x_0)(1+x_i)(2-x_0-x_i)/(1-P)$. Expand $1/(1-P)=(1+P)\sum_{n\ge0}P^{2n}$. Every term of this integrand expansion is nonnegative. Its tail after $L$ terms is bounded by $96\int(P^{2L}-P^{2L+2})$: $2-x_0-x_i\le4(1-P)$ and $(1-x_0)(1+x_i)\le8(1-|P|)\le8(1-P^2)$. The elementary cosine moments in the [rational replay](check_distinct_electric_contacts.py) give at $L=256$, rounding both sides outward,
$$
 \frac{4107931}{10^6}\le C_4\le\frac{4107935}{10^6},\qquad
 -\frac{532786}{10^6}\le\frac{C_4-24b}{2}\le-\frac{532784}{10^6}.
$$
The last coefficient belongs to $\beta B_f\cdot B_p$ before either clover prefactor. Its sign uses both adjacent kinetic steps and the middle Fock integration. The finite replay also checks the exact orientations of the middle-link rotations on noncommuting $SU(2)$ links.

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a1393ac8ad51b27f17243d73e4dafaf365b94b42
[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/stage30_20261124/wilson/ward/current_and_ward.md
[fock]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure.md
