# A volume-uniform electric-spin tail in the physical Wilson trace

On the spatial $N^3$ torus use the original Gauss-invariant Wilson–Majorana transfer $T=K^{1/2}vFK^{1/2}$, either bare mass sign $|m|\le1/2592$, and $\beta=4/g^2\ge4$. Space is periodic and the ordinary thermal trace has antiperiodic temporal spin. The proof applies to any temporal period $M\ge3$ and $N\ge8$. The one-bond multipliers of the positive kinetic convolution are $\lambda_l=2e^{-\beta} I_{l+1}(\beta)/\beta$ for spin $l/2$. Write $u_l=\log(\lambda_0/\lambda_l)$ for the kinetic cost. Measure all electric labels on one time slice with the commuting Peter–Weyl projectors in the physical state $T^M/\operatorname{Tr}_{\rm phys}T^M$.

For every nonempty set $S$ of spatial bonds there are absolute constants $A,c,C>0$, the same for every $S$, such that
$$
 \Pr\!\left\{\sum_{e\in S\,\mathrm{bonds}}u_{l_e}\ge h\right\}
 \le C e^{-ch},\qquad h\ge A\beta |S|.
 \tag{24}
$$
The comparison keeps each exterior gauge charge fixed. This removes the spin-structure and sign free-energy hypotheses in (1) for the canonically scaled separated current and the scalar electric contact.

## Comparing fixed internal spin labels

For any group of vertices which is a union of the tiles specified below, let $I$ contain every spatial bond with both endpoints in the group. Delete every spatial plaquette factor that meets $I$ and set the spatial fermion hops on $I$ to zero. Keep every temporal kinetic convolution. Write $B=vF$ and $B_0$ for the resulting slice multiplication. Each deleted bond touches at most four plaquettes and each Wilson deficit is at most two. Interpolate the two spatial gluino hops of each bond to zero. The partially reduced shift is a contraction throughout. The [relative two-row estimate and form comparison](tube_review.md#disconnecting-the-spatial-bond-in-fixed-gauge-charge-sectors) therefore applies at each bond with a common constant. Iteration gives
$$
 e^{-C\beta |I|}B_0\le B\le e^{C\beta |I|}B_0 .
$$
The detached transfer $T_0=K^{1/2}B_0K^{1/2}$ has the internal link convolutions as tensor factors before the Gauss projection. The comparison holds on the physical sector and after compression to any fixed internal labels.

Let $P$ denote their joint projector and $Z=\operatorname{Tr}_{\rm phys}T^M$. Hölder on the $M$ time steps gives
$$
 \Pr(P)^M\le \frac{\operatorname{Tr}_{\rm phys}[(PTP)^M]}{Z}.
$$
Indeed $T^{1/2}P T^{1/2}$ has the same nonzero eigenvalues as $PTP$, and the single marked trace is $\operatorname{Tr}(T^{1/2}PT^{1/2}T^{M-1})$. Positive min–max using the form comparison in both numerator and denominator costs at most $e^{C\beta M|I|}$ in this ratio.

For an exterior irreducible representation of spin $q_v$ at each internal vertex $v$, denote its exterior multiplicity-space partition by $Z_{\rm rest}(\boldsymbol q)\ge0$. All outside Gauss constraints are imposed. Each internal bond label supplies one representation at each endpoint, dual at one end. In the detached physical trace its partition contribution is therefore
$$
 \left(\prod_{e\in I}\lambda_{l_e}\right)^M
 Z_{\rm rest}(\boldsymbol q)
 \prod_v\dim\operatorname{Inv}\!\left(V_{q_v}\otimes
              \bigotimes_{e\in I:\ e\ni v}V_{l_e/2}^{(\!*\,)}\right).
 \tag{25}
$$
Here $V_j$ is the spin-$j$ representation and the endpoint dual has the same spin. The last product is at most $\prod_{e\in I}(l_e+1)^2$, since a multiplicity of any irreducible cannot exceed the dimension of the internal tensor product. If every incident bond is internal, the only exterior factor at $v$ is its site Fock space. The six canonical modes comprise two color triplets. Each exterior algebra of one triplet contains spins zero and one, so $q_v\le2$. If any bond is external, a nonzero summand of (25) requires $q_v\le\frac12\sum_{e\in I:e\ni v}l_e$. The parity of $2q_v+\sum_{e\in I:e\ni v}l_e$ is even at every vertex in a nonzero summand.

Partition each coordinate circle into intervals of two sites, using one interval of three if the length is odd. The products are tiles with side lengths two or three. For a fixed nonzero summand of (25), keep only the parity label $l_e\bmod 2$ on each internal bond *between* tiles. In each tile choose the least even integer $H\ge2+\max_{v\,\mathrm{in\ tile}}q_v$. On every bond within that tile assign the new label $H+(l_e\bmod 2)$. At every vertex there are at least three incident intra-tile bonds; their spins lie between $H/2$ and $(H+1)/2$. The sum of any two of them dominates any other single incident spin and also $q_v$. Every off-tile internal spin is at most $1/2$. Thus the largest of all spins, including $q_v$, is at most the sum of the others. Parity is preserved. Iterating the $SU(2)$ Clebsch–Gordan interval proves that these two conditions suffice for a singlet: the possible doubled resultant spins of a tensor product fill their parity interval in steps of two, and its minimum is the larger of the parity remainder and twice the largest doubled spin minus the sum of all doubled spins. In particular the new multiplicity is at least one.

Write $E(I)=\sum_{e\in I}u_{l_e}$, and let $E_\partial(I)$ be the same sum on internal bonds incident to a vertex with at least one exterior bond. The replacement has cost at most
$$
 C\beta |I|+C E_\partial(I).
$$
Indeed each tile contains at most $27$ sites. Each $H$ is bounded by a constant plus six times the largest original boundary label of the tile or its incident bonds. A boundary bond occurs for at most its two endpoint tiles. The required scalar estimates, for any fixed positive integer $D$, are
$$
 u_{Dl+D}\le C_D(\beta+u_l),\quad
 \log(l+1)\le\epsilon u_l+C_\epsilon\beta,\quad
 \sum_{l\ge0\,\mathrm{labels}}e^{-\epsilon u_l}\le C_\epsilon(1+\beta).
$$
The Bessel ratio satisfies $2(n+1)/\beta\le I_n(\beta)/I_{n+1}(\beta)\le1+2(n+1)/\beta$ by the recurrence and $I_{n+2}<I_{n+1}$ for integer $n\ge1$. Positivity and monotonicity also follow from the [adjacent-ratio bounds](../wilson_signed_electric_flux/README.md#4-the-signed-temporal-plaquette). Multiplication of these ratios gives $u_l\le l\log(1+2(l+1)/\beta)$ and $u_l\ge c l\log(1+l/\beta)$ for $l\ge C\beta$, by retaining the final half of the factors in the lower bound. These two estimates prove all three assertions, splitting at $C\beta$.

The full detached partition contains the replacement assignment in each exterior $\boldsymbol q$ sector separately. The factor $Z_{\rm rest}(\boldsymbol q)$ in (25) is unchanged. Different $\boldsymbol q$ are orthogonal even if their replacements coincide. Compare in each sector and sum. The common product of trivial multipliers cancels and the $M$th root divides the logarithm of the multiplicity. Absorbing it by the preceding scalar estimates gives, for a specified internal assignment,
$$
 \Pr(P)\le
 \exp[C_0\beta |I|-\tfrac34 E(I)+C_1 E_\partial(I)] .
 \tag{26}
$$

## Finding a boundary with small cost

Start with the tiles containing an endpoint of any marked bond in $S$. Include all tiles out to graph distance $r$ from these seed tiles, with $r=0,1,\ldots$ until the entire torus is included. Adjacency means sharing a face. Write $I_r$ for all internal bonds at this stage, $E_r=E(I_r)$ and $E_{\partial,r}=E_\partial(I_r)$. The periodic tile graph has at most $(2r+1)^3$ tiles within distance $r$ of a given tile. Hence $|I_r|\le C|S|(r+1)^3$. Every vertex of the preceding stage now has all its neighbors inside, giving
$$
 E_{\partial,r}\le E_r-E_{r-1}\quad (r\ge1),\qquad
 E_{\partial,\mathrm{full}}=0 .
$$

Choose $0<\delta<1/2$ with $C_1\delta\le1/8$. For a joint configuration with seed cost at least $h$, take the first $r$ with $E_{\partial,r}\le\delta E_r$. It exists by the full-torus identity. Each preceding stage $j\ge1$ violates this inequality, so $E_j>E_{j-1}/(1-\delta)$. Consequently
$$
 E_r\ge h(1-\delta)^{-\max(r-1,0)}.
$$
The polynomial $(r+1)^3(1-\delta)^{\max(r-1,0)}$ is bounded. Thus $h\ge A\beta|S|$, with sufficiently large absolute $A$, makes $E_r$ larger than any prescribed fixed multiple of $\beta |S|(r+1)^3$ at that first stage.

Sum (26) over all assignments possible at that stage. Its last term costs at most $E_r/8$. Reserve $E_r/8$ for summing independent integer labels, which costs at most $[C(1+\beta)]^{|I_r|}$ by the scalar bound. Of the remaining $E_r/2$, one portion pays this factor, the comparison $C_0\beta|I_r|$, and $\beta |S|(r+1)^3$. The other supplies an exponential $e^{-c h}$. Summation over $r\ge0$ of $e^{-\beta|S|(r+1)^3}$ is uniformly bounded. This proves (24) for every spacing and either mass sign, using the original link-label law throughout.

## The unmodified current and the signed coincident contact

Given $b>0$ and a fixed power $d\ge0$, choose $A_b$ sufficiently large. The high-label kinetic cost in (24) then gives
$$
 \mathbb E_Q[l^d\,\mathbf1_{l>A_b\beta}]\le C_{b,d}e^{-b\beta}.
 \tag{27}
$$
This follows by summing $j^d e^{-c u_j}$ for integers $j>A_b\beta$. Below this cutoff $l(l+2)\le C_{A_b}\beta l\log(1+l/\beta)$ for integers $l\ge1$. The [physical one-bond entropy estimate, Eq. (3)](README.md#2-a-sharper-physical-electric-moment) bounds the latter logarithmic moment. Thus $\mathbb E_Q l(l+2)\le C\beta$. The physical thermal norms of the color-contracted kinetic rows in (2), after dividing the original current by $g$, are bounded at both endpoints; the same bounds on the unchanged magnetic and commutator terms were proved in §1. Thermal Cauchy–Schwarz at the actual time offsets and the [exact two-leaf contact comparison](README.md#2-a-sharper-physical-electric-moment) give the unconditional version of (1):
$$
 \frac{|\langle S(x)O(y)\rangle|}{g^2}
 +\frac{|\langle |F_{0i}(x)|^2\rangle|}{g^2}
 \le C,\qquad 3\le d_t\le N-3 .
 \tag{28}
$$
Here $S,O$ are the original bare curvature–gluino current and probe components, and $F_{0i}$ is the original temporal clover. The second term is its signed same-site electric square. The bound holds for every $N\ge8$ and $|m|\le1/2592$, including any mass trajectory in this interval along $g^2=K_0/\log N$. Further, the canonically scaled current differs from the nearest-plaquette proxy of §3 by at most $C_b e^{-b\beta}$ in both endpoint thermal quadratic norms (square roots of the two orderings), by (27) with $d=2$ and an enlarged $A_b$. Any time-separated thermal pair with a second canonically scaled original row or bounded physical operator obeys the same discrepancy bound. The relative time can vary with $N$ so long as the original marked strips for two currents are disjoint.

The bound controls the currents appearing with each global supersymmetry ghost. Renormalization and cancellation of the Wilson and mass variations in the Ward identity for the same measure remain open. Equation (28) contains no factors converting the dimensionless canonical fields into renormalized continuum distributions. [Independent screening proof](screening_review.md) · [Independent Gauss and transfer audit](screening_audit.md)

Take in particular a commuting global SUSY ghost polarization and multiply it by a time profile constant over all space, equal to one on an interior temporal slab and zero near the thermal seam. For a step profile the central time difference has bounded total variation in time, so its sum of absolute values over the four-dimensional lattice is at most $C N^3$ times the polarization norm. Place an original curvature–gluino probe at a time separated from the boundary transitions. The change in the canonically scaled ghost-linear boundary-current pairing on replacing the current by its local proxy is bounded by $C_b N^3 e^{-b\beta}$, component by component for all four polarizations. On logarithmic running this is at most $C_b N^{3-4b/K_0}$. Any prescribed polynomial engineering factor is absorbed by choosing the fixed angular cutoff constant $A_b$ larger. The estimate controls the difference of the two charge insertions on a macroscopic slice; the Ward identity still contains the variation of the action. [Original spinor variation and Ward identity](../stage30_20261124/wilson/ward/current_and_ward.md)

### Spatial separation on a common time slice

Equation (28)'s two-current estimate also holds when the two original lattice supports are disjoint but their temporal strips meet. For adjacent central times, spatially disjoint marks acting on the common slab differentiate distinct kinetic bond kernels. Their marked-step product is exactly the original joint insertion. For central times two steps apart there is no common kinetic differentiation. In either case the actual kinetic or half-step placements after (2) give nonnegative transfer gaps, including zero; thermal Cauchy–Schwarz at the endpoints is sufficient. Cyclic reversal gives the corresponding gaps across the temporal seam, with the original spin sign.

For coincident central times keep the joint Berezin source. Write $G=(vF)^{1/2}K^{1/2}$, so $T=G^\dagger G$. For a spatial source polynomial $O$ its marked transfer is $T_O=G^\dagger H_O G$ with $H_O=F^{-1/2}F[O]F^{-1/2}$. The [coherent-row bound (8)](../stage35_20261124/sources/physical_resolution_transfer_bound.md) bounds $\|H_O\|$ by the product of the pointwise row norms times a fixed constant for two rows. For two magnetic marks, this gives $C|F_x||F_y|$; spatial thermal Cauchy–Schwarz and the [spatial clover second moment](../wilson_signed_magnetic_contact/README.md) bound the bare pair by $C/\beta$.

For each colored skew generator $D$ in an electric clover put $a_D=\operatorname{Tr}(P_{\rm G}T^{N-1}D^\dagger T D)/Z$ where $P_{\rm G}$ is the Gauss projector. The [colored-intermediate estimate](current_review.md#the-signed-electric-contact) and (27) give $a_D\le C\beta$. Keep $T$ on the kinematic space inside this colored intermediate. In a mixed electric–magnetic term each time ordering costs $\beta^{-1}$ times a pairing of $GD$ on one side with $H_OG$ (or its adjoint ordering) on the other. The two squared thermal norms cost at most $C\beta$ and $C\langle|F_y|^2\rangle_{\rm spatial}\le C/\beta$. This gives the same bare bound.

For two electric clovers on spatially disjoint bonds the joint layer gives $D_xD_yT_O$, $D_xT_OD_y$, $D_yT_OD_x$, and $T_OD_xD_y$, each divided by $\beta^2$ with its original spin and color coefficients. The two middle terms are bounded before division by $\|H_O\|\sqrt{a_{D_x}a_{D_y}}\le C\beta$. In the first term move $D_y$ across $T_O$, and in the last move $D_x$ across. The new commutator is $[D,T_O]=G^\dagger H'_D G$ with
$$
 H'_D=(D\log v)H_O+F^{-1/2}\,D(F[O])\,F^{-1/2}.
$$
Both coherent rows here are pure gluino components with constant coefficients in their site frames. Each ordered term has fixed left and right canonical operators multiplying $F$. The relative derivative of $F$ and each half-conjugated canonical row are bounded as in [§1](README.md#1-placing-the-derivative-on-the-physical-time-slice). The normalized spatial expectations of $H_D^{\prime\dagger}H'_D$ and $H'_D H_D^{\prime\dagger}$ are at most $C\beta$ by the spatial staple second moment. Cauchy–Schwarz with $a_D$ therefore costs at most $C\beta$ before division. This proves the claim on equal-time disjoint supports. When fields collide on a shared kinetic bond the differentiated kernel has an additional contact; the scalar contact in (28) uses its separate exact formula.

## Finite matrices at logarithmic spin cutoff

The proof actually bounds the fully repeated mark before the first application of Hölder. For a positive operator $X$ write $\|X\|_M=(\operatorname{Tr}X^M)^{1/M}$ on the physical space; for a general operator this is the Schatten norm with $|X|$ in place of $X$. For the projection $P_{\rm bad}$ onto the event in (24),
$$
 \frac{\|T^{1/2}P_{\rm bad}T^{1/2}\|_M}{\|T\|_M}\le C e^{-ch},
 \qquad M\ge3,\qquad h\ge A\beta |S|.
 \tag{29}
$$
For a fixed assignment $P$ the numerator equals $\operatorname{Tr}[(PTP)^M]^{1/M}$. It was this quantity divided by $\|T\|_M$ that the detached comparison bounded in (26). The event projector is dominated by the sum of the first-good-region assignment projectors used in the proof of (24), all in the same commuting spectral resolution. Apply congruence by $T^{1/2}$, positive eigenvalue order, the Schatten triangle inequality, and the same convergent sum as before. Finite partial sums converge in Schatten norm by that bound. Since the spatial transfer is unchanged as $M$ varies, sending $M\to\infty$ gives (29) also in operator norm relative to $\|T\|_{\rm phys}$.

Fix $K_0>0$ and $g^2=K_0/\log N$. Given $D>0$, let $P$ project all spatial bonds to $l\le L=\lceil A_D\beta\rceil$. Choose $A_D$ large enough that the right side of (29) for a one-bond violation, summed over $3N^3$ bonds, is at most $N^{-2D}$. Its operator version and its Schatten version both hold for this union. In particular, with $Q=I-P$,
$$
 \|QT^{1/2}\|_{2M}^2\le N^{-2D}\|T\|_M,\qquad
 \|QT\|_M\le N^{-D}\|T\|_M,\qquad
 \|T-PTP\|_M\le 2N^{-D}\|T\|_M .
$$
The first inequality is (29) for the union, the second is Hölder, and the last follows by taking the two outside projections separately. They include $M=\infty$.

For a marked step $W=JT/\sqrt\beta$ use one physical color contraction at a time. The angular operator $J$ preserves every bond label, and its fixed-label norm is at most $Cl$. On $l>L$, (29) bounds $\|P_l T\|_M/\|T\|_M$ by $Ce^{-cu_l/2}$. Summing with the factor $l/\sqrt\beta$ costs at most $N^{-D}$ on enlarging $A_D$. The retained operator norm is at most $CL/\sqrt\beta$, and it commutes with $P$. This controls the difference between the original angular mark and its literal compression $PWP$. Take adjoints for the other coherent row. Each unchanged magnetic or commutator mark is $T^{1/2}BT^{1/2}$ with $\|B\|\le C\sqrt\beta$ after canonical normalization. The first estimate above controls its compression by Hölder. For the scalar coincident contact use its joint step from [§6](README.md#6-finite-physical-matrices-on-the-logarithmic-trajectory): the polynomial angular part on the shell $\max(l_e,l_b)=j$ costs at most $C(1+j)^2$ times a polynomial in $\beta$, and the shell projector is dominated by the sum of the two individual label-$j$ projectors. The centered double-derivative mark has relative norm at most $C(1+\beta^2)$ before canonical scaling. Thus, with $A_D$ enlarged to absorb fixed polynomial factors, the relative Schatten and operator norm errors for these original marks are at most $N^{-D}$.

For any fixed number of original marked slots separated as required by their clover supports, telescope the $N$ factors of the trace and use Schatten Hölder of order $N$ in each slot. Each marked norm divided by $\|T\|_N$ is at most a fixed polynomial in $N$, and the normalized unmarked factor costs one. This proves any prescribed inverse-power accuracy with angular cutoff $L=\lceil A_D\beta\rceil$, including for disjoint marks a fixed number of lattice steps apart. The partition-function normalization follows either by the same argument or by $(1-\epsilon)^N\le Z_P/Z\le1$ with $\epsilon=\operatorname{Tr}(T^NQ)/Z$. The thermal states differ in trace norm by at most $2\sqrt{N\epsilon}+N\epsilon$. Local matrix entries retain the evaluation by Haar moments in §7. The [independent long-gap estimate](screening_audit.md) gives a second proof for macroscopically separated marks.

In operator norm, after normalizing $T$ and $T_P=PTP$ by their own physical norms, their difference is at most $4N^{-D}$. For the corresponding vacuum-subtracted Hamiltonians $H=-N\log(T/\|T\|_{\rm phys})$ and $H_P=-N\log(T_P/\|T_P\|)$ on the finite range, the [fractional-power integral in §7](README.md#7-norm-resolvent-approximation-to-the-physical-hamiltonian) gives
$$
 \big\|(1+H)^{-1}-P(1+H_P)^{-1}P\big\|
 \le \frac{C}{N\log N}
$$
for sufficiently large fixed $D$ (for example $D=8$) and $A_D$. Here the finite resolvent is extended by zero. This is a comparison at the same spatial spacing. The stronger inverse-fourth-power error in §7 uses its larger spin cutoff.

## Bounded integer static charges

Put one static representation of integer spin $s_v\le J$ at each site of a nonempty set of $p$ sites. Denote its ordinary positive Gauss-projected thermal partition by $Z_{\rm stat}$. The static factor is transported through every time step in the original time direction. Then
$$
 e^{-C_J\beta M p}\le \frac{Z_{\rm stat}}{Z}\le e^{C_J\beta M p}.
 \tag{30}
$$
In particular the change in free energy per time step of two adjoint charges is bounded independently of their separation and the spatial period.

First apply (24) in the static sector itself. Including the static factors in the complement changes the interior spin bound to $2+J$. All other steps of (25)–(26) continue to hold with constants depending on $J$. Take the tiles containing the specified sites and their face-neighbor tiles, with internal bonds $I$. All charged sites are interior and $|I|\le C p$. In either trace the event $E(I)\le A_J\beta p$ has probability at least $1/2$ for sufficiently large $A_J$, by the joint tail. Apply the time-replication inequality to its spectral projection in the numerator. Its compressed partition to power $M$ bounds the full numerator times $2^{-M}$ from below. Detach the internal bonds in both source and target as before.

For this comparison first decompose the *common gauge–Fock complement without the static factors* into the spins $q_v$. At charged sites $q_v\le2$ because all their incident bonds lie in $I$. At a boundary vertex there is no added static factor, so a contributing assignment still gives $2q_v\le\sum_{e\in I:e\ni v} l_e$. Each numerator multiplicity is bounded by $(2J+1)^p\prod_{e\in I}(l_e+1)^2$. In the denominator use the tile construction with $H\ge2+\max(q_v+J)$ on each tile (the least even integer suffices). For a target static charge include its spin as an additional leg in the singlet test. Its integrality preserves parity. The polygon inequalities hold since there are at least three comparable large legs, and $H$ bounds each of the exterior and static spins. The new energy is at most $C_J(\beta p+E(I))\le C'_J\beta p$. The number of numerator assignments in this event is at most $\exp[A_J\beta p/4]\big(\sum_{l\ge0}e^{-u_l/4}\big)^{|I|}$. Comparing within each common exterior block, this factor and every other cost, including the multiplicity and $2^M$, are bounded by $e^{C_J\beta M p}$. The proof works in either direction, giving (30). It supplies no positive continuum energy scale for confinement or screening.
