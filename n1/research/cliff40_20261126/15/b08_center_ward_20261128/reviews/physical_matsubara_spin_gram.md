# Coercivity of the full physical Wilson source at fermionic frequencies

Issue 149, Wilson–Majorana B08.3, original thermal Wilson–Majorana law. OpenAI Codex for Li Botao. Use the original electric and magnetic clover groups $E,B$, temporal-spin index $\sigma=\pm1$ and the directed contractions $G_{\sigma,XY}(u)$ at separation $u$, including coincident times and the coherent spin factor. For a temporal frequency $p=(2j+1)\pi/N$ write $\widetilde G_\sigma(p)=\sum_{u=0}^{N-1}e^{-ipu}G_\sigma(u)$, where the sum covers the lattice time slices. Take zero spatial momentum. The signed integration and the four original leaves remain in each entry.

At the fixed positive endpoint $m=1/2592$, and throughout $-b/\beta\le m\le0$ for each fixed $b<u_0=4803/10000$, the Hermitian part of $\sigma\widetilde G_\sigma(p)$ has an unrestricted lower bound $c_b g^2 I_2$ independent of every temporal frequency and sufficiently large period, with $g^2=K/\log N$, $\beta=4/g^2$. This includes the negative test $m=-12/(25\beta)$. The same matrix bound holds at every spatial Fourier momentum. At the positive endpoint the original two-history fitting determinant made from the six Fourier-transformed rows has a strictly positive coefficient at $p=\pi/N$ in (5) below. The original mass test uses the six rows at $u=N/3$.

## The original spacetime sources

Let $V=N^4$, $\Pi_\sigma=(I+\sigma\gamma_0)/2$. At a site $x$ the map $B_X(x)$ from an external spinor to gluino spin and color sums $\gamma_r\gamma_s F_{rs}(x)$ over the three original planes in group $X$. The sink with the same blades and real clover vectors equals $-B_X(x)^*$ because each Euclidean bivector is anti-Hermitian. For a unit plane coefficient vector $v=(v_E,v_B)$, form $\Phi(x)=V^{-1/2}e^{ipx_0}[v_E B_E(x)+v_B B_B(x)]\Pi_\sigma$. It is a matrix with external spin columns. Translation invariance, with the seam sign on lifted time coordinates, gives exactly
$$
 \sigma v^*\widetilde G_\sigma(p)v
 =\left\langle\operatorname{Tr}(\Phi^*D_m^{-1}\Phi)\right\rangle_m .
 \tag{1}
$$
At a kernel the integrand times the vacuum Pfaffian is understood as the oriented two-gluino cofactor. An additional spatial plane wave in $\Phi$ proves the corresponding identity at an allowed spatial momentum.

Electric blades reverse temporal spin; magnetic blades preserve it. Within either group the spin trace of the product of two distinct blades vanishes after projection. Thus the Hilbert–Schmidt square $\operatorname{Tr}(\Phi^*\Phi)$ is the spatial and temporal average of
$$
 2|v_E|^2\sum_{i\;{\rm spatial\ axes}}|F_{0i}|^2+
 2|v_B|^2\sum_{i<j\;{\rm spatial\ plane\ labels}}|F_{ij}|^2 .        \tag{2}
$$
The gauge-field clover bounds make this quantity fieldwise bounded. Its expected value, after division by $g^2$, is bounded above and below by positive constants at the positive endpoint by the [rooted Maxwell comparison](positive_endpoint_quantitative_window.md#entropy-per-site-and-the-two-plaquette-comparison). In the negative strip the [absolute-law local Maxwell limit and square moments](one_loop_thermal_scalar.md) give the same statement in the absolute law. In that limit each scaled clover is a nonzero linear curl with a Fourier multiplier nonzero on an open momentum set. These bounds persist on the good event below by its exceptional absolute probability and the uniform higher clover moments (or the fieldwise bound and exponentially small exception).

## Fieldwise disk bound and signed removal

Let $W=\operatorname{Re}D_0$ and $S_\mu$ be the sum of the two Wilson parallel shifts on their complementary $\gamma_\mu$ spin projectors. Each $S_\mu$ is unitary on the entire lattice, including the temporal seam, and $D_m=mI+\sum_\mu(I-S_\mu)$ over the four coordinate axes. For $m>0$, weighted Cauchy–Schwarz with weights $m,2,2,2,2$ gives
$$
 \|D_m f\|^2\le(m+8)\left[m\|f\|^2+
 \tfrac12\sum_{\mu\;{\rm coordinate\ axes}}\|(I-S_\mu)f\|^2\right]
 =(m+8)\operatorname{Re}(f,D_m f).
$$
Congruence by $D_m^{-1}$ yields $\operatorname{Re}D_m^{-1}\ge I/(m+8)$. At zero mass the fieldwise inequality holds wherever the inverse exists by continuity. Its lower bound for the original integrated cofactor also follows by positive-mass continuity at fixed finite volume.

For the negative strip take the [four-dimensional good boxes at $d=u_0/\beta$](../physical_period/signed_temporal_decay.md#positive-comparison-on-the-fine-lattice). If no box is defective, $W\ge dI$, and the original sea is positive. The zero-mass version of the disk bound gives
$$
 D_m^*D_m=D_0^*D_0+2mW+m^2I
 \le [8+b^2/(u_0\beta)]W,\qquad
 \operatorname{Re}D_m\ge(1-b/u_0)W .
$$
Thus on that event $\operatorname{Re}D_m^{-1}\ge(1-b/u_0)I/[8+b^2/(u_0\beta)]$. The bad-event absolute undivided source, in units of the original signed partition, is at most $C_b\beta e^{-c_b\beta^2}$ for these uniformly bounded source columns. Indeed in [the mass-removal cofactor inequality (3)](../physical_period/signed_temporal_decay.md#a-scalar-minimum-modulus-estimate) set the conjugating tilt to zero. Arbitrary unit rows then cost at most $C_b\beta$; if $v_{\rm bad}$ counts the defective sites, the remaining loss is $e^{C_bdv_{\rm bad}}$. The positive auxiliary law of any specified failing boxes is at most $e^{-c\sum |B|}$ and $|B|\ge c'\beta^2$. Sum the resulting nonempty subsets; their total is bounded by $C N^4 e^{-c''\beta^2}\le e^{-c_b\beta^2}$ eventually, since $\log N=K\beta/4$. The original and auxiliary normalizers have ratio tending to one. The same argument without the two source rows bounds the exceptional vacuum. These bounds include singular fields. Together with (1)–(2) they prove the claimed uniform matrix lower bound. At the negative test the limiting good-field coefficient relative to the contact (2) is at least $(1-4800/4803)/8=1/12808$.

## Exact phase of the differentiated complete column

At fixed $p$ the two spin matrices satisfy $\widetilde G_-=-\widetilde G_+^*$, with the matrix adjoint interchanging the plane ends. This follows from $D_m^*=\gamma_5D_m\gamma_5$, since the blades commute with $\gamma_5$ and it switches $\Pi_+$ to $\Pi_-$. The Fourier phase in the source column in (1) is the same before and after the conjugation; polarization gives the matrix identity. It extends to the weighted cofactors by continuity. Let $h$ be the quadratic form of $\widetilde G_+(p)$ on the full source vector $(1,1)$. Then for the Fourier transforms of the six vacuum-normalized original rows
$$
 \widetilde c_1=2\operatorname{Re}h,\qquad \widetilde c_2=2i\operatorname{Im}h,
 \qquad
 \widetilde c_1(\widetilde s_2+2\widetilde\tau_2)
 -\widetilde c_2(\widetilde s_1+2\widetilde\tau_1)
 =4i\sin(p)|h|^2 .                                                    \tag{3}
$$
Indeed the two current combinations equal the centered differences of $c_1$ and $c_2$, respectively, with Fourier multiplier $i\sin p$. Equation (1) bounds the magnitude in (3) below by $c_b g^4|\sin p|$ at the two physical tests. At the smallest thermal frequency this supplies an original complete-column determinant lower bound of order $g^4/N$.

## The original fitting column at the smallest thermal momentum

Now fix $m=1/2592$. The exact spatial-sheet bound and the expectation of the clover square give $\|G_\sigma(u)\|\le C_m g^2e^{-M d_N(u)}$ for $M=\log(1+m)$, $d_N(u)=\min(u,N-u)$. This holds including the adjacent cuts: on the fine field both clovers keep their spinor on its marked sheet. At any fixed signed displacement all entries divided by $g^2$ converge to their Wilson–Maxwell values by the [rooted finite-patch inverse and spatial-tail proof](positive_endpoint_frequency.md#the-matching-lower-rate), which applies to a coincident contraction as well. On the antiperiodic lift fold negative displacements into $[-N/2,N/2]$; the seam factor cancels the sign of $e^{-ipN}$ at every allowed $p$. Dominated convergence at $p_N=\pi/N$ gives $\widetilde G_+(p_N)/g^2\to a_m I_2$. More explicitly, at zero external momentum insert the [four-dimensional midpoint clover curl in (4)](../../b08_running_domain/signal/sources/compact_ward_root.md#1-the-limiting-covariance-of-two-clovers-at-fixed-period) and the free Wilson inverse. The sine part of its numerator is odd under simultaneous reversal of all four momenta. The scalar part, even separately in each coordinate, only pairs equal planes: an off-diagonal curl covariance either vanishes or is odd in two individual coordinates. Axis permutations equate the six remaining integrals. With $\widehat k_i=2\sin(k_i/2)$, $h_i=\cos(k_i/2)$, $W(k)=\sum_{i\;{\rm axes}}(1-\cos k_i)$ and $s(k)=\sum_{i\;{\rm axes}}\widehat k_i^2$, the common three-plane value is
$$
 a_m=18\int_{[-\pi,\pi]^4}
 \frac{(m+W(k))h_0^2h_1^2(\widehat k_0^2+\widehat k_1^2)}
 {s(k)[(m+W(k))^2+\sum_{i\;{\rm axes}}\sin^2 k_i]}\,
 \frac{d^4k}{(2\pi)^4}>0 .                                           \tag{4}
$$
The factor $18$ counts two projected spins, three colors and three planes. An optional harmonic Fourier value at the single point $k=0$ has zero infinite-lattice measure. Positivity follows on any open set where the displayed numerator is strictly positive.

Write $h_E$ for the electric sink paired with the full source in $\widetilde G_+(p)$. Reflection and translation invariance give equality of the two mixed orders at every separation in this physical ensemble [by the directed reflection identity](../physical_period/hot36_projected_orbit.md#directed-entries-and-reflection). Thus their Fourier transforms coincide, and $\widetilde\tau_1\pm\widetilde\tau_2$ equal $2i\sin p$ times $h_E$ and $-\overline{h_E}$, respectively. For the two independently integrated products made from these Fourier rows,
$$
 \frac{\widetilde c_1\widetilde\tau_2-\widetilde c_2\widetilde\tau_1}
      {i\sin(p_N) g^4}
 =4\frac{\operatorname{Re}(\overline h h_E)}{g^4}\longrightarrow8a_m^2,
 \qquad
 \left|\frac{\widetilde s_2\widetilde\tau_1-\widetilde s_1\widetilde\tau_2}
 {\widetilde c_1\widetilde\tau_2-\widetilde c_2\widetilde\tau_1}\right|
 \le C_m/N^2 .                                                        \tag{5}
$$
For the rate let $f=\widetilde G_{+,EE}-\widetilde G_{+,BB}$. The two-spin identity gives the numerator $-2i\sin^2p\operatorname{Im}(\overline h f)$. All directed time-space-averaged rows at zero spatial momentum are real by the quaternionic spin symmetry, and the exponential sheet bound gives $|\operatorname{Im} h|+|\operatorname{Im} f|\le C_m g^2|p_N|$ by summing $|u|e^{-M|u|}$. Their moduli are at most $C_mg^2$. Division by the determinant limit proves (5). In particular the Fourier quotient has vanishing $N$-scaled mass even at this fixed strictly positive bare mass. Transferring such a residual to the original mass condition would require a comparison with the original separation before forming its two products.

## Negative test and the fully periodic comparison

Uniformly on the same original strip $-b/\beta\le m\le0$ with $b<u_0$, still at $p_N=\pi/N$, one has
$$
 \frac{\widetilde c_1\widetilde\tau_2-\widetilde c_2\widetilde\tau_1}
      {2i\sin(p_N)|h|^2}=1+O_b(\beta^8/N^2),\qquad
 \left|\frac{\widetilde s_2\widetilde\tau_1-\widetilde s_1\widetilde\tau_2}
 {\widetilde c_1\widetilde\tau_2-\widetilde c_2\widetilde\tau_1}\right|
 \le C_b\beta^4/N^2 .                                                \tag{6}
$$
Here the periodic spin ensemble enters as an intermediate comparison. The thermal masses, sources and normalizers on the left of (6) are the original ones.

To verify the seam comparison, use the same defective rectangles at both spin seams. Each open rectangle trivializes the spin signs by site signs. The positive auxiliary box-probability proof and the cofactor removal proof above use local changes, the source norms and the bound on the auxiliary Hermitian part; all are unchanged at periodic spin. In particular at each seam the exceptional undivided vacuum and two-row integrals are exponentially small in $\beta^2$ relative to its auxiliary vacuum. Its signed normalization is the positive good-field integral up to this relative error. On the good set both spin closures have singular spectrum in $[(u_0-b)/\beta,16]$. The [Chebyshev winding comparison (11)](../../b08_running_domain/signal/sources/compact_ward_root.md#5-a-bound-on-the-whole-odd-thermal-subspace) bounds the ratio of their positive vacuum Pfaffians between the exponentials of $\pm C_b N^3\beta e^{-c_b N/\beta}$ at every good field. The degree below $N/2$ cannot detect the seam in a closed nearest-neighbor trace. Thus their normalized good measures differ by the same relative order up to $O_b(e^{-c_b\beta^2})$.

On a good field each inverse between temporal sheets of periodic distance $l$ has norm at most $C_b\beta e^{-c_b l/\beta}$. Conjugate by the exponential of the temporal distance with slope $c_b/\beta$; the change of the temporal shifts has norm at most $e^{c_b/\beta}-1<(u_0-b)/(2\beta)$ for sufficiently small $c_b$. Place the spin cut opposite a source at zero. For $|l|\le N/4$ on the time cover the resolvent identity across the two cut hops bounds the inverse difference by $C_b\beta^2 e^{-c_b N/(4\beta)}$. For larger $|l|\le N/2$ use the individual sheet bound on both closures. Shifting the cut by a site sign keeps the comparison for the lifted original contraction, since the two clovers leave the gluino at its marked site. The spatially averaged source and summed sink have bounded norm product. Combining the good-field estimates and exceptional two-row estimate proves that, in the lifted cell $-N/2<l\le N/2$, replacing the original signed rows with their fully periodic spin counterparts costs $O_{b,k}(N^{-k})$ in their entire temporal sum for every fixed $k$. This uses $\beta=4\log N/K$, $K>0$ fixed.

In the fully periodic ensemble sum each directed plane pair over the full four-dimensional displacement with unit Fourier phase. All four axes can be permuted. Reflecting time conjugates the Clifford matrices by $\gamma_5\gamma_0$ and exchanges the two external spin projectors. Both curvature and blade acquire the same sign for each plane containing the reflected axis. Consequently the projected trace of each individual pair after summing the displacement equals half the spin trace when the coherent exterior $\sigma$ has been removed. The scalar contribution of two plane labels now depends only on whether they agree and how many axes they share, since a permutation reversing a plane reverses both curvature and blade. In the three-plane electric group and in the three-plane magnetic group there are exactly three identical ordered pairs and six distinct ordered pairs sharing one axis. Hence at periodic zero Fourier momentum the two diagonal sums are exactly equal, even with the full interacting sea. The signed normalization and the action are invariant under these transformations.

The preceding seam comparison accordingly gives a superpolynomial error in the difference of the two diagonal sums of the lifted, unphased thermal rows. Introducing $e^{-ip_N l}$ costs $O_b(p_N^2\beta^4)$ in its real part and $O_b(|p_N|\beta^3)$ in its imaginary part, since the time rows are real and $\sum_l |l|^j\beta e^{-c_b|l|/\beta}\le C_{b,j}\beta^{j+2}$ for $j=1,2$. The same imaginary bound holds for $h$. Thus $|\operatorname{Re} f|\le C_b p_N^2\beta^4$ and $|\operatorname{Im} f|+|\operatorname{Im}h|\le C_b|p_N|\beta^3$. In the thermal ensemble $h_E=(h+f)/2$ by equality of the ordered mixed entries. Since $|h|\ge c_b g^2$ by (1), the real correction $\operatorname{Re}(\overline h f)/|h|^2$ is $O_b(p_N^2\beta^8)$. Substituting in the two products of (5) gives (6).

The [sparse Wilson test](../physical_period/check_odd.py) verifies the coherent sign, the adjoint relation at all three thermal frequencies, the positive-endpoint contact bound and all three determinants in (3) and (5) on a complete nonflat period-three orbit.
