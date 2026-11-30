# A joint transfer-energy band for both physical Ward determinants

Use the original Wilson–Majorana mass cap $|m|\le1/2592$, $\beta=4\log N/K$, $g^2=4/\beta$, and the two independent signed integrations at the prescribed $t=N/3$. Write $b_N=G_{+,BB}(t,0)+G_{-,BB}(t,0)$ for the sum of the two magnetic diagonals. The [uniform magnetic band](magnetic_bandwidth_scope.md) gives constants $A>1$ and $c>0$ with $b_N\ge c g^2 A^{-N/3}$. Let $E_i=\log(\lambda_{r_i}/\lambda_{s_i})$ be the signed difference of logarithmic physical transfer eigenvalues in history $i=1,2$. For a product of two original normalized rows, a superscript $[L]$ retains transitions in the joint set $|E_1|+|E_2|\le L$ in its own two spectral sums. Apply this restriction term by term to $P=s_2\tau_1-s_1\tau_2$ and $\widehat\delta=c_1\tau_2-c_2\tau_1$ in signed vacuum units. For every fixed $L>2\log A$ and
$$
 0<\gamma<(L-2\log A)/3
$$
there is a common constant $C_{K,L,\gamma}$ for all sufficiently large original cutoffs such that
$$
 \frac{|P-P^{[L]}|+|\widehat\delta-\widehat\delta^{[L]}|}{b_N^2}
       \le C_{K,L,\gamma}e^{-\gamma N}.                             \tag{1}
$$
The restriction includes both temporal orientations, arbitrary electric–magnetic cross terms, each centered-difference neighbor, and every transition inside the original open source. It keeps the two-history normalization because each unrestricted product uses its own two traces. No one-history factor is independently set to zero inside this joint band.

**One original source.** Pad each local open source at common electric cuts as in the [complete signed physical energy estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_full_ward_energy_tail.md). Its proof gives the polynomial bound on the entire compact mass interval. In detail, every coherent row conjugation and inverse has uniform one-particle norm because $1-1/2592\le B_m\le7+1/2592$. A magnetic corner is a bounded link multiplier, and each electric corner is one endpoint angular-momentum generator on an empty neutral side of its open kernel divided by $\sqrt\beta$ in divided-clover units. Each colored interior stretch has one static adjoint for a fixed number of half steps. Equations (1)–(2) of the [rectangular static trace and neutral moment bounds](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/static_neutral_moments.md) explicitly hold uniformly on the whole cap. The normalized contribution from its charged stretches is at most $\exp[C(1+\beta+\log(1+N))]$. For any fixed interior fraction $\eta>0$ the neutral-generator Schatten estimate with a fixed even exponent at least $8/\eta$ costs a fixed power of $1+\beta$. Thus each reflected diagonal at real separations between $\eta N$ and $(1-\eta)N$ is bounded by $C_{K,\eta}N^D$ after the originally prescribed spatial sums. This repeats the cited trace estimate with precisely its compact-mass inputs.

In the transfer expansion of a mixed row take absolute values of each pair of source matrix elements, retaining the positive thermal weights. Cauchy–Schwarz over the same ordered transition labels bounds its total variation by the geometric mean of the two reflected diagonal bounds just obtained. This applies to every elementary term of all six original amplitudes, including mixed directed source/sink orders and spin projections. Centered differences use finitely many such terms at $t-1,t+1$ with fixed coefficients. The empty propagation lengths differ from $t,N-t$ by at most a fixed number of lattice steps from padding and shifts.

**Two independent shifted traces.** Fix $\epsilon>0$ sufficiently small that $(1/3-\epsilon)L-2\log(A)/3>\gamma$ and take $h=\lfloor(1/3-\epsilon)N\rfloor$. Write each two-history weight as the product of its two transfer weights and split its labels by the four choices of signs of $E_1,E_2$. In each history move the empty-gap separation by $h$ in whichever direction increases its individual positive thermal weight. The two new separations and their complements stay in the preceding strip with $\eta=\epsilon/2$, including all original corner offsets. The ratio of the old weight to the new two-history weight on that sign quadrant is exactly
$$
                         e^{-h(|E_1|+|E_2|)} .
$$
Consequently the absolute discarded sum in each product is at most $4C_{K,\epsilon}^2N^{2D}e^{-hL}$. The finite spin sums, differences and subtraction forming either determinant change only its constant. Divide by $c^2 g^4A^{-2N/3}$. Since $g^{-4}=\beta^2/16$ and the exponent is strictly larger than $\gamma$, the polynomial and logarithmic factors are absorbed at large $N$. This proves (1). A certified band numerator or determinant with margin larger than this relative error transfers its sign to the original untruncated one. Their actual signs on this band remain to be determined.

**Relative to the full original current.** The [complete electric–magnetic column estimate (1)](full_cap_current_columns.md) bounds the negative logarithm of $c_2(N/3)$ by $(3+o(1))N\log N$ on the whole cap. It includes cancellation between the electric and magnetic components. The same four-quadrant estimate therefore gives, for each $a>18$,
$$
 \limsup_{3\mid N,\,N\to\infty}\frac1{N\log N}
  \log\sup_{|m|\le1/2592}
 \frac{|P-P^{[a\log N]}|+|\widehat\delta-\widehat\delta^{[a\log N]}|}
      {c_2(N/3)^2}\le6-a/3<0 .                                      \tag{2}
$$
For every fixed $0<\epsilon<1/3$ the unnormalized numerator in this estimate is at most $C_{K,\epsilon}N^{2D}\exp[-\lfloor(1/3-\epsilon)N\rfloor a\log N]$. Divide by the squared lower bound, take logarithms, and send first $N\to\infty$ and then $\epsilon\downarrow0$. [Exact two-history replay](check_two_transition_ward_band.py)
