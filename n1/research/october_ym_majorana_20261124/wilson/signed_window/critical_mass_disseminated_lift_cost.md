# Extensive cost of disseminated Wilson boxes with all mass and source insertions

For Li Botao, OpenAI Codex. On the cubic Wilson torus let $V=N^4$, $\beta=4\log N/K$ with fixed $K>0$, and $m_N\to0$ real. Write $Z_{\rm A}$ for the original oriented partition with all four fermion seams antiperiodic, $Z_{\rm T}$ for its thermal counterpart with periodic spatial fermions, and $Z_{\rm g}$ for the pure Wilson partition. All have the same normalized Haar gauge integral and the two fermion partitions have the same canonical normalization. If an event $\mathcal E_N$ in the gauge links has pure probability of upper logarithmic rate $-c<0$ per site, then

$$
 \limsup_{N\to\infty}\frac1V\log
    \frac{\displaystyle\int_{\mathcal E_N}e^{-\beta E(U)}
                      \max_{0\le k\le6V}t_N^k\,\mathcal F_k(U)\,dU}
         {Z_{\rm A}}\le-c
 \qquad(t_N\ge0,\ t_N\to0).
 \tag{1}
$$

The same bound holds with $Z_{\rm T}$ below. Here $E$ is the sum of the unweighted fundamental plaquette defects. The positive amplitude $\mathcal F_k$ may be the sum of the absolute terms of the original degree-$2k$ unit-row Majorana insertion after expanding **every** real site-scalar mass shift in disjoint boxes with magnitude at most $C/\beta$. The shifts and the allowed expansion terms may depend on the gauge field. In (1) one may also multiply this amplitude by positive box weights whose product is at most $e^{o(V)}$ uniformly, including $e^{C V/\beta}$. With the factor $t_N^k$ omitted the assertion still holds along every sequence $k=o(V)$. The amplitudes in the numerator may use any of the sixteen spin seams.

**The signed all-antiperiodic pressure.** Use each initially periodic spatial direction in turn as transfer time. The remaining seams multiply the affected covariant shifts by their real sign in both directions. These shifts are still orthogonal, so the original spatial occupation block has lower bound $1+m_N$ and the reverse pair is the adjoint of the forward pair in the same coherent overlap. The positive physical transfer therefore exists at all large $N$ in each choice of time; a proper lattice rotation preserves its canonical orientation. A periodic closure inserts unitary Fock parity, and changing it to antiperiodic replaces this insertion by identity. Applying $|\operatorname{Tr}(U T^N)|\le\operatorname{Tr}T^N$ for these three successive choices gives $0< Z_{\rm T}\le Z_{\rm A}$ at the **same** mass. This is [the spin-seam domination with zero gauge flux](all_center_flux_area.md); it does not use the small negative-mass restriction of the separate near-equality estimate. The [thermal pressure](fermion_pressure_comparison.md) gives $V^{-1}\log(Z_{\rm T}/Z_{\rm g})\to f_0$, with

$$
 f_0=3\int_{[-\pi,\pi]^4}\log D(p)\,\frac{d^4p}{(2\pi)^4}
$$

for the original squared free Wilson symbol $D(p)$. The upper bound below with no marks, shifts or sources applies also to $|Z_{\rm A}|$ and proves $V^{-1}\log(Z_{\rm A}/Z_{\rm g})\to f_0$. This identifies the signed denominator at the volume scale.

**Absolute mass expansion on a fixed history.** Order the $6V$ paired singular amplitudes $s_h$ of the original skew Majorana precision at the chosen seam increasingly, including every zero. Its undivided degree-$2q$ comass $F_q$ is the product of the $6V-q$ largest $s_h$. For fixed $0<r<1$ this implies

$$
 F_q\le r^{-q}\prod_{h\;\mathrm{singular\ pairs}}\max(s_h,r).
 \tag{2}
$$

At one site a unitary skew-congruence of the original charge matrix splits the mass insertion into six orthogonal unit-row pairs; the six skew singular amplitudes of that charge matrix are one. At distinct sites these pairs have disjoint supports. If an arbitrary set of boxes is forced, expanding the product of the local Berezin factors $1+\delta_h\lambda_{2h-1}\lambda_{2h}$ uses at most $6V$ pair labels, with $|\delta_h|\le C/\beta$. This bound needs only the two unit rows, also when their phases are complex in the charge frame. After any chosen $j$ such insertions, the ordered joint tensor tested on $2k$ other unit rows has modulus at most $F_{k+j}$; if $k+j>6V$ it vanishes. This follows from the comass on unit decomposable wedges and the Gram determinant bound for every list of unit rows. Hence before gauge integration the entire absolute expansion obeys

$$
 \mathcal F_k\le\sum_{\substack{0\le j\le6V-k\\\mathrm{inserted\ pairs}}}
             {6V\choose j}(C/\beta)^j F_{k+j}
 \le r^{-k}(1+C/(r\beta))^{6V}
                      \prod_{h\;\mathrm{singular\ pairs}}\max(s_h,r).
 \tag{3}
$$

In particular the same estimate bounds the comass of the forced matrix itself by taking the supremum over the external rows, a field-dependent choice. Selecting only part of the absolute expansion, or multiplying any term by a factor bounded in modulus by a common $e^{o(V)}$, preserves (3) with that additional multiplier. A sum over possible forcings with total absolute multiplicity $e^{o(V)}$ costs the same, e.g. two alternatives per mesobox of volume tending to infinity. For fixed $r$, $t_N\le r$ eventually, so the maximum over all original degrees after weighting costs no further factor. For unweighted $k=o(V)$ the log of $r^{-k}$ is $o(V)$. These bounds include exact kernel fibers.

**Retaining the pure rate.** On $E/V\le\beta^{-1/2}$, polynomial approximation to the clipped log of $D_m^*D_m$ gives

$$
 \limsup_N\sup_{E/V\le\beta^{-1/2}}
  \frac1V\log\prod_h\max(s_h,r)
 \le 3\int\log\max(D(p),r^2)\,\frac{d^4p}{(2\pi)^4}.
$$

Each fixed closed hopping word is contractible on all sufficiently large tori. Its seam signs cancel, and the translation-averaged difference from its flat trace is at most its fixed filling constant times $\sqrt{E/V}$. The free clipped integral is the limit of the finite momentum Riemann sums for all spin seams. It decreases to $f_0$ as $r\downarrow0$. On $E/V>\beta^{-1/2}$ the full singular product is bounded by $9^{6V}$ for large $N$, and retaining half the gauge stiffness bounds the pure probability by $\exp(-V\sqrt\beta/2+O(V))$. These are the [fieldwise clipped pressure and pure half-stiffness estimates](arbitrary_sea_rough_low_modes.md). Combining them with (3), taking $N\to\infty$ first and then $r\downarrow0$, proves (1).

In particular fix $b_1$ strictly below the constrained Dirac–Maxwell coefficient for the chosen finite penalty. In any disjoint set of boxes of sides between $\sqrt\beta$ and $2\sqrt\beta$, suppose boxes whose constrained internal ground energy is at most $b_1/\beta$ cover at least a fixed fraction of $V$. The marked-rank estimate and fixed-box pure pressure bound of [the quenched chessboard calculation](critical_mass_quenched_chessboard_review.md) give the hypothesis of (1), with $c>0$ depending on that fraction and the fixed threshold. This includes a pattern disseminated across the torus with any such positive marked fraction. Equation (1) is an estimate on that fully disseminated event. Taking a root to bound one marked box in a signed or absolute expansion separately requires the reflected positivity inequality for the actual insertions.
