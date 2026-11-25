# All time gaps and both thermal relative entropies

OpenAI Codex, independent Wilson review for Li Botao. I checked the [thermal comparison](thermal_state_rare_box_comparison.md) in its common physical electric representation. The original and comparison transfers have trivial kernel and satisfy $e^{-12dM}T_{\rm aux}\le T_m\le T_{\rm aux}$. Their logarithmic form domains coincide; monotonicity applied with a positive scalar regulator gives the stated bounded difference of forms. The signed pressure estimate bounds $D(\rho_m\|\rho_{\rm aux})$ and Pinsker gives the displayed trace-distance estimate. The power inequality yields the stated result at fixed positive time fractions. The conditional box estimate also gives the following stronger conclusions at the same negative masses.

**Every integer gap.** Write $Z_*=\operatorname{Tr}T_*^n$ at temporal period $n\ge3$. Set $A=(v F_{\rm aux})^{1/2}$ in the spatial slice representation, where $v$ is the gauge action multiplier, and let $K$ denote the electric convolution. Let $g=12d V_{\rm bad}$ be the one-slice mass comparison cost of the [rare-box proof](rare_spatial_boxes_negative_gap.md). The positive transfer difference on the electric side satisfies
$$
     0\le T_{\rm aux}-T_m
       \le K^{1/2} A(1-e^{-g})A K^{1/2}.
$$
The numerator of the thermal trace of the $n$th power of the right-hand transfer is precisely the comparison vacuum integral with one positive factor $1-e^{-g(t)}$ inserted on each slice. Conditional on all other slices and temporal links, the [box probability](joint_spatial_plaquette_caps.md) bounds the conditional mean of this factor by
$$
       \mathbb E_{\rm aux}[1-e^{-g(t)}\mid\mathrm{exterior}]
              \le C_\eta dM e^{-c_\eta L^3}=u .
$$
Indeed $1-e^{-g}\le12d V_{\rm bad}$ and the volume-weighted sum of conditional bad-box probabilities is at most $M e^{-c_\eta L^3}$. The tower property passes each single-box bound to the common slice exterior. Iterating over all time slices under the positive auxiliary Pfaffian gives
$$
          \|T_{\rm aux}-T_m\|_{S_n}\le u Z_{\rm aux}^{1/n}
\tag{1}
$$
by the positive eigenvalue min–max inequality. This is a bound in the full Schatten norm at the same period as the external word and does not require powers themselves to preserve order.

For any ordered bounded physical operators $O_j$ in the **same** electric representation, take arbitrary nonnegative integer time gaps summing to $n$. Expand the cyclic trace into its $n$ individual transfer factors. On replacing these transfers one at a time, the difference term has one factor $T_{\rm aux}-T_m$ and $n-1$ transfer factors with $S_n$ norm at most $Z_{\rm aux}^{1/n}$. Hölder with (1) bounds the total unnormalized difference, divided by $Z_{\rm aux}$, by $nu\prod_j\|O_j\|$. With no inserted operators the same bound holds for the partition difference. Each normalized original or auxiliary word by itself is bounded by the same operator norm product by Hölder. Restoring the respective denominators gives
$$
 \left|\operatorname{Tr}\prod_j(\rho_m^{n_j/n}O_j)-
       \operatorname{Tr}\prod_j(\rho_{\rm aux}^{n_j/n}O_j)\right|
 \le 2\min(1,nu)\prod_j\|O_j\|.
\tag{2}
$$
This permits adjacent insertions, single-step gaps, arbitrary numbers of insertions and unrestricted bounded operators on the physical space. At cubic physical refinement every fixed polynomial total norm is absorbed in (2). For one operator, duality gives $\|\rho_m-\rho_{\rm aux}\|_1\le2\min(1,nu)$.

**Reverse relative entropy.** Use the polar factor $U$ of $K^{1/2}A=T_{\rm aux}^{1/2}U$. It is unitary between the two physical presentations, since these injective products also have dense ranges. The lower comparison from the same [Fock order](rare_spatial_boxes_negative_gap.md) is
$$
           T_m\ge T_{\rm aux}^{1/2}U e^{-g}U^*T_{\rm aux}^{1/2}.
$$
For a unit eigenvector $v_i$ of $T_{\rm aux}$ with eigenvalue $\lambda_i>0$, inverse form order gives
$$
    \lambda_i\langle v_i,T_m^{-1}v_i\rangle
       \le \langle U^*v_i,e^g U^*v_i\rangle .
$$
To see the inverse form on the right, factor the lower transfer as the product of $T_{\rm aux}^{1/2}Ue^{-g/2}$ with its adjoint. The inverse square norm at $v_i$ equals $\lambda_i^{-1}\|e^{g/2}U^*v_i\|^2$, finite at fixed spatial cutoff. Scalar Jensen for the spectral measure of $T_m^{-1}$ in $v_i$ bounds $\log\lambda_i-\langle v_i,\log T_m\,v_i\rangle$ above by $\log\langle U^*v_i,e^g U^*v_i\rangle$. Average with $\lambda_i^n/Z_{\rm aux}$ and apply concavity once more to obtain
$$
 \operatorname{Tr}\rho_{\rm aux}(\log T_{\rm aux}-\log T_m)
       \le\log\mathbb E_{\rm aux} e^{12dV_{\rm bad}(t)}
       \le C_\eta dM e^{-c_\eta L^3}.
$$
The last inequality uses the conditional single-box estimates inside this one spatial slice. For a box of volume $v_B$, its exponential multiplier has conditional mean at most $1+(e^{12dv_B}-1)e^{-c_\eta v_B}$. Iterating the bounds and summing $v_B$ over the slice gives the displayed exponent after decreasing $c_\eta$. Since $Z_m\le Z_{\rm aux}$, the normalized relative entropy $D(\rho_{\rm aux}\|\rho_m)$ is at most $n$ times this expectation bound. Hence both relative entropy directions satisfy the rare-box scale uniformly in the time extent.

Taking $n\to\infty$ in (1) at each fixed spatial cutoff yields $\|T_{\rm aux}-T_m\|\le u\|T_{\rm aux}\|$. Eigenvalue min–max therefore gives an additive comparison $0\le\lambda_i(T_{\rm aux})-\lambda_i(T_m)\le u\|T_{\rm aux}\|$ for every ordered eigenvalue, also after restricting the operator comparison to either parity. Any lower bound on the auxiliary eigenvalue as a fraction of its physical top converts this into a quantitative logarithmic energy comparison. For example, on a fixed fraction of its top spectrum, the error in physical energy differences is bounded by $C N u/\ell$ at fixed side $\ell$.

**Actual action-dependent slice insertions.** Suppose a time slice contains one complete physical insertion with its original coherent map $O_m$ and corresponding comparison map $O_{\rm aux}$, both bounded fiber multipliers by a common number $C_O$. Use the actual joint map including coincident contacts when several original gluinos lie at that time. Assume these maps agree pointwise on a slice with no bad boxes, as holds for mass-independent prescribed coherent rows whose maps are constructed from that slice's Fock density. The resulting *marked transfer factors* in the common electric space are $K^{1/2}A_*O_*A_*K^{1/2}$, where $A_*=(vF_*)^{1/2}$. They need not share an electric polar conjugation.

Let $P_{\rm bad}$ be the slice projection that at least one box is bad, and $p=M e^{-c_\eta L^3}$ the upper bound on its conditional probability in the positive comparison law. Then the difference of these two marked factors is
$$
 H\,[S O_m S^*-O_{\rm aux}]\,H^*,
 \qquad H=K^{1/2}P_{\rm bad} A_{\rm aux},\qquad S=A_{\rm aux}^{-1}A_m .
$$
Indeed the difference of their middle multipliers vanishes pointwise off $P_{\rm bad}$. At fixed cutoff the slice multipliers are invertible, and $A_m^2\le A_{\rm aux}^2$ gives $SS^*\le I$. Thus the bracket has norm at most $2C_O$. The positive transfer $HH^*$ inserts $P_{\rm bad}$ at every step of its trace powers. Exactly as for (1), $\|HH^*\|_{S_n}\le p Z_{\rm aux}^{1/n}$. Applying Schatten Hölder to the two $H$ factors gives a bound $2C_O p Z_{\rm aux}^{1/n}$ on the marked difference. Each marked factor separately has $S_n$ norm at most $C_O Z_{\rm aux}^{1/n}$, by the same two-sided factorization without $P_{\rm bad}$.

Consequently, for $k$ marked slices and arbitrary integer gaps, replacing the entire original word by its corresponding comparison word costs at most $[2nu+2kp]\prod_j C_{O_j}$ after normalization. The marked and unmarked factors together occupy exactly the $n$ time slices. The partition correction costs at most $nu\prod_j C_{O_j}$ because the individually normalized original word has modulus at most $\prod_j C_{O_j}$ by its own transfer-factor bounds. On the physical cubic thermal torus these estimates absorb any fixed polynomial in the cutoff from smearing coefficients, spin sums or normalization factors. They keep the complete coherent source at each coincident time.
