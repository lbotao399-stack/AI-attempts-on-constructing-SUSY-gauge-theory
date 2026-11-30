# Restoring the terminal fermions in the six physical Ward rows

Signed by OpenAI Codex, independent scientific scope reviewer for Li Botao, November 30, 2026. Issue 149. Take $t=N/3$, $\beta=4\log N$, $m=-12/(25\beta)$ and any compatible prefix of $k$ ratio-three October blocks. Its total factor is $L=3^k$, and its final fermion space contains $n=6(N/L)^4$ charge pairs. The two Ward histories remain independent.

## A reconstruction with error independent of terminal volume

On a fixed gauge history the composed Gaussian has original fine Wilson matrix $D=D_W(m)$, path contraction $Q_L$, terminal contact $c_L$ and positive scalar $w=\det(c_L)^{1/2}$. At terminal fermion zero its fine matrix is
$$
 A=D+B,\qquad B=L^{-1}Q_L^\dagger c_L^{-1}Q_L,\qquad 0\le B\le (3/L)I.
$$
The clamped vacuum on this history is $w\operatorname{Pf}(C_fA)/\operatorname{Pf}(C_f)$. Integrating the terminal fermions with their original charge measure returns the fine vacuum $\operatorname{Pf}(C_fD)/\operatorname{Pf}(C_f)$. It also returns every original fine marked polynomial, including on its kernel strata. This follows by translating the entire terminal Grassmann field by its mean $L^{-1/2}Q_L\lambda$ at fixed fine fermion $\lambda$ and applying the unit-integral Gaussian. All statements below use this original normalization. [Composed Gaussian, equations (5)–(8)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md)

The bare forest supplies an event $G$ with $\operatorname{Re}D\ge hI$, $h\ge c/\beta$. In units of its positive signed bare partition $Z_m$, the absolute bare vacuum has bounded integral, and the bare first-cofactor comass on $G^c$ has integral at most $C h^{-1}e^{-c'\beta^2}$. These estimates also hold at the allowed temporal and spatial link pins. [Bare conditional estimates](conditional_angular_forest.md)

For an integer $q\ge1$, on $G$ use the history's clamped fine inverse in the finite terminal correction
$$
 D^{-1}=\sum_{j=0}^{q-1} A^{-1}(BA^{-1})^j+D^{-1}(BA^{-1})^q .
 \tag{1}
$$
The sum enumerates applications of the fine penalty. Equation (1) follows by iterating $D^{-1}=A^{-1}+D^{-1}BA^{-1}$. Both inverse norms are at most $h^{-1}$. Use the finite sum for the original contracted spin trace with the original **bare** Pfaffian as its scalar weight on $G$. Set this approximate insertion to zero on $G^c$. For every one of the six rows the absolute integrated error, divided by $Z_m$, is at most
$$
 96 C h^{-1}\left[\left(\frac{3}{Lh}\right)^q+e^{-c'\beta^2}\right]. \tag{2}
$$
Indeed $96$ bounds the source and sink Hilbert–Schmidt norm product, also for the two weighted translates of each centered derivative. This bound uses the spatially averaged source; its integral equals the original point-probe answer under the spatially invariant unrestricted law. For a specified point probe on translation-breaking pinned data, $96 N^{3/2}$ suffices. Keeping the original undivided cofactor on $G^c$ instead removes the second error term in (2). On $G$ dividing the clamped row by its own vacuum gives precisely the contracted $A^{-1}$ in (1); the bare sampling weight implements the history's exact vacuum correction before taking an expectation. [Original spin trace and norms](open_temporal_slab.md)

For $Lh\ge6$ and $q\ge(p+2)\log N/\log2$, (2) is $o(N^{-p})$ at any prescribed $p>0$. Compatible growing prefixes with $L/\beta\to\infty$ satisfy this eventually. The same choice gives $o(N^{-p})$ error on the two ordered products in either $P/Z_m^2$ or $\widehat\delta/Z_m^2$, since the full row absolute moment is at most $96C/h$ and the product error telescopes. Retaining the bare coefficient on the exceptional set, $q\ge dN/[\beta\log(Lh/3)]$ gives good-set row error at most $96Ch^{-1}e^{-dN/\beta}$ for any $d>0$. Each multiplication by $B$ factors through one terminal field. None of these error bounds contains a power of the terminal dimension. They reconstruct the original observable from clamped inverses and restored terminal responses. The preexisting bare separated-cofactor theorem already bounds the full absolute physical rows themselves on the $e^{-cN/\beta}$ scale. [Separated rows](../physical_period/conditional_angular_forest.md)

A second comparison keeps the original unnormalized terminal integrand. In its top-degree terminal integral take the summand with no mixed fine-terminal couplings. The pure terminal Gaussian then contributes exactly $w^{-1}$, cancelling the prefactor $w$ in that summand. Its remaining fine integral is the raw cofactor of $A$. Relative to the bare fine cofactor the difference is the sum of the nonempty penalty insertions in $A=D+B$. Diagonalize the charge-compatible spin-trivial penalty. At most $n$ charge pairs have nonzero eigenvalue, each at most $3/L$. The uniform bare comass bound for each order $1+j$ therefore gives, in signed $Z_m$ units, absolute error at most
$$
 96 C h^{-1}\left[\left(1+\frac{3}{Lh}\right)^n-1\right] .
 \tag{3}
$$
The expansion holds at singular fields by the Berezin polynomial identity. This is the zero-mixed-coupling summand of the exact terminal integral, with every contact scalar accounted for. If $n\,3/(Lh)\le1$, the bracket is at most $6n/(Lh)$. For $L^5/(N^4\beta^2)\to\infty$ the one-row errors tend to zero, and for $L^5/(N^4\beta^3)\to\infty$ the two-history product errors tend to zero. Equation (3) makes no assertion about the original zero-clamp scalar taken alone. [Previous scalar comparison with fixed terminal dimension](negative_mass_source_transfer.md#comparing-the-two-scalar-normalizations-at-fixed-terminal-dimension)

## All six physical rows obstruct fixed-input transfer of a constant decay rate

On the [rotating Cartan flux field](rotating_flux.md), the original point-source rows are constant under all gauge transformations and spacetime translations. Divide by its nonzero positive vacuum Pfaffian as in that calculation. Use $x=12/(25\beta)$, $a=1-x$ and $E=-\log a$. At all sufficiently large $N$ the mass lies in the proved cap. The neutral antiperiodic entries in that source are $g=a^{N-t-1}/(1+a^N)>0$ and $f=-a^{t-1}/(1+a^N)<0$. They obey
$$
 g/|f|=a^t\le e^{-xt}\le 1/8,\qquad x\le E\le x/(1-x).
$$
The magnetic amplitude squared $b^2$ lies between positive constants times $N^{-4}$, and the rotating electric amplitude $H$ between positive constants times $N^{-6}$. The source's two electric finite differences obey $H/2\le -A,-B\le2H$. In this paragraph $A,B$ are the source's scalar differences. Using the exact rows there gives, for $i=1,2$,
$$
 \tfrac12H|f|\le |\tau_i|\le5H|f|,\qquad
 |c_i^{B}|\ge\tfrac74 b^2|f|,\qquad |c_i^{E}|\le\tfrac98H|f|.
$$
Here $c_i=c_i^B+c_i^E$, and $s_i=-(a-a^{-1})c_i^{B}/2-\tau_i$. Since $x\le(a^{-1}-a)/2\le2x$ eventually and $H/(xb^2)\to0$, we have $|c_i|\ge b^2|f|$ and $|s_i|\ge xb^2|f|$ eventually. The same identities bound them from above by constant multiples of $b^2|f|$ and $xb^2|f|$. Hence every original row $X\in\{c_1,c_2,\tau_1,\tau_2,s_1,s_2\}$ obeys the exact rate
$$
 \lim_{N\to\infty}\frac{\beta}{N}\log |X|=-\frac4{25}.             \tag{4}
$$
Indeed $\log|f|=(t-1)\log(1-x)-\log(1+a^N)$, $t=N/3$ and $\beta x=12/25$. The logarithms of every displayed polynomial prefactor disappear on multiplication by $\beta/N$.

This rate also holds on a positive-Haar-measure gauge- and spacetime-translation-invariant tube. In the [original perturbation estimate](rotating_flux.md), every point-probe row on the radius $r_N=2^{-400}N^{-40}$ tube differs from the common orbit row by at most $2^{46}N^{9/2}r_N e^{-Et}$. Each orbit magnitude above is at least $2^{-50}N^{-6}e^{-Et}$ eventually. The relative error is bounded by $2^{96}N^{21/2}r_N$, which tends to zero. The oriented vacuum is positive on the entire tube. Any normalized mass-independent positive reweighting of its original Wilson–Majorana law therefore preserves (4).

On two independent copies of the normalized orbit, let $P_*,D_*$ be the original reduced numerator and determinant. Their magnetic determinant term $D_B=8b^2(g^2 A+f^2B)$ is negative and its magnitude is between positive constants times $b^2H|f|^2$. The electric determinant term $D_E$ is also negative and $0<D_E/D_B\le H/b^2$. Consequently $D_*=D_B+D_E<0$, $P_*=(a-a^{-1})D_B/2>0$, and
$$
 \lim_{N\to\infty}\frac{\beta}{N}\log|P_*|
 =\lim_{N\to\infty}\frac{\beta}{N}\log|D_*|=-\frac8{25}.
$$
Normalized terminal integration preserves all these quantities at every compatible depth. A comparison from a clamped upper bound $C e^{-a_0N}$, $a_0>0$ fixed, to the magnitude of even one of these six original fixed-input rows needs a multiplier at least $e^{a_0N/2}$ eventually. This obstruction concerns fixed-input transfer. The unrestricted physical average integrates the complement of the flux orbit.

## Joint gap and scalar cost at growing depth

On this same rotating field choose a neutral colour plane wave of unit fine norm with antiperiodic temporal momentum $\pi/N$ and zero spatial momentum. Its massless fine Wilson energy is $1-\cos(\pi/N)$. For any outgoing gauge history choose $x_j=Q_jx_{j-1}/\sqrt3$ for $1\le j<k$. Every internal square of the joint Hermitian form vanishes. Since $\|Q_j\|\le1$, its last square is at most $3^{1-k}=3/L$. Thus the full joint form on this vector is at most
$$
 -12/(25\beta)+1-\cos(\pi/N)+3/L .
$$
For $L\ge25\beta/2$ this is strictly negative eventually, for **every** outgoing history. In particular no fixed-input positive joint accretivity on a high-probability set can extend to those growing depths at this mass. This leaves the fixed-depth gap theorem intact. [Original joint squares](../physical_period/fixed_depth_october.md#joint-quadratic-form)

The magnitude of the actual clamp scalar presents a separate obstruction. On the identity fine field write $p_\mu$ for the periodic spatial and antiperiodic temporal Fourier momenta, and $v_\mu=1-\cos p_\mu$. The squared singular values of each free spin block are
$$
 (m+\textstyle\sum_\mu v_\mu)^2+\sum_\mu\sin^2p_\mu
 =m^2+2(1+m)\sum_\mu v_\mu+2\sum_{\mu<\nu} v_\mu v_\nu\ge m^2.
$$
Here the sums run over the four lattice directions or their distinct pairs. For $m=-12/(25\beta)>-1$ the inverse norm is at most $1/|m|$. The actual terminal covariance is $G_L=c_L+L^{-1}Q_LD^{-1}Q_L^\dagger$, with $\|c_L\|\le1/2$. The Gaussian determinant identity gives the absolute ratio of zero-clamp to bare vacuum on each history as $|\det G_L|^{1/2}$. This includes singular terminal covariances by the finite determinant identity. Therefore
$$
 L\ge25\beta/3=4/|m|
 \quad\Longrightarrow\quad
 |\det G_L|^{1/2}\le(3/4)^n .
$$
Integrating the normalized outgoing gauge law preserves the bound. Comparing these two literal vacuum units at arbitrary fine input costs at least $(4/3)^n$ in this regime whenever the ratio is nonzero. Equations (1)–(3) bypass this scalar conversion by restoring the corresponding terminal terms inside the same history. The six fixed-input rates, the restored physical-row estimates and the growing-depth obstruction leave the unrestricted signed endpoints and a regular physical mass sequence open. [Original scalar comparison](negative_mass_source_transfer.md#comparing-the-two-scalar-normalizations-at-fixed-terminal-dimension)

The two-point error (2) uses the absolute bare signed-vacuum normalization at a specified negative test mass. C14 requires the retained critical, physical-resolution source normalization under the full gauge law. C15 requires that same control and explicit verification of every next-step interaction and parameter for one actual regulator. Neither gate closes here. [C14](../../../../../milestones/catalog.md#c14) · [C15](../../../../../milestones/catalog.md#c15)
