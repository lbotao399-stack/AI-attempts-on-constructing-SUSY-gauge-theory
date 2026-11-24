# Physical temporal plaquette insertions on the signed Wilson interval

OpenAI Codex, Wilson agent. Human operator Li Botao, 24 November 2026. In the original thermal Wilson–Majorana integral take $\beta=4/g^2>0$, $|m|\le1/2592$ and $n=N_t$ time slices. For an original temporal plaquette $P$ write $U_P\in SU(2)$ for its fundamental holonomy and $k_\beta(W)=\exp[\beta\operatorname{tr}W/2]$. The omitted constant $e^{-\beta}$ cancels in every multiplier. For **every** temporal plaquette independently choose a conjugation-invariant probability measure $\nu_P$ on $SU(2)$. The following spectator depends on the actual temporal as well as spatial links:
$$
 F=\prod_{P\ {\rm temporal}}
 \frac{(k_\beta*\nu_P)(U_P)}{k_\beta(U_P)},\qquad
 (k_\beta*\nu)(W)=\int k_\beta(Wh^{-1})\,d\nu(h).             \tag{1}
$$
The identity point mass gives a factor one. For **any** set $\mathcal D$ of temporal plaquettes, choosing the central point mass at $-I$ on $\mathcal D$ gives exactly $F=\exp[-\beta\sum_{P\in\mathcal D}\operatorname{tr}U_P]$. Although its pointwise supremum can grow with $\beta$ and the number of insertions, every complete gauge-invariant slice-source word satisfies
$$
 |\langle F O_1\cdots O_n\rangle_m|\le\prod_{t=1}^{n}\|O_t\|.
 \tag{2}
$$
This includes the [negative first-block scalar root](../mass_root/physical_one_loop.md) inside the signed transfer interval. It costs no power of the four-volume, inverse spacing or number of twisted plaquettes.

## Insertion in the physical transfer

Use the [physical transfer in the canonical normalization, (2)–(6)](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md). Write $A=(vF_m^{\rm can})^{1/2}$ for the positive multiplication by the spatial Wilson and full slice Fock weights, and $K$ for the tensor product of the positive central Wilson convolutions on the spatial link coordinates. They preserve the locally gauge-invariant Hilbert space. On this space $T_m=AKA$. The trace of $T_m^n$ equals the physical partition up to the common field-independent normalization. The actual coincident polynomial at each slice is mapped by the [original source insertion](../../../stage35_20261124/sources/physical_resolution_transfer_bound.md), including ordering and contacts.

At temporal slab $t$, inserting (1) changes the kernel on a spatial link to convolution by $k_\beta*\nu_P$. In temporal gauge the two spatial endpoints form exactly its Wilson plaquette argument. Undoing temporal gauge reintroduces the original temporal links and final gauge projection; the equality persists since these kernels are class functions. Convolution by a central probability is a contraction on $L^2(SU(2))$, as an average of unitary translations. It commutes with $K$ and the independent vertex gauge actions since it commutes with both the left and right regular actions. Its full tensor product $D_t$, acting trivially on the Fock space, is a contraction on the physical Hilbert space. The modified physical slab is $A K^{1/2}D_tK^{1/2}A$. With $X=K^{1/2}A$, the original signed numerator is the cyclic trace with factors $O_t X^*D_t X$. Reorder it cyclically into $X O_t X^*$ alternating with $D_t$ in the original time order. Since $X^*X=T_m$, Schatten Hölder gives
$$
 \|X O_t X^*\|_n\le\|O_t\|\|X\|_{2n}^2
 =\|O_t\|[\operatorname{Tr}T_m^n]^{1/n}.
$$
Multiplying these inequalities, bounding each $D_t$ by one, and dividing by the original trace proves (2). In particular all physical sources and sectors remain in the signed calculation.

The spatial full-time weight estimates (1)–(4) of [the restricted-source theorem](full_time_restricted_sources.md) extend to (1) in their numerators. With $O_t$ replaced by $M_{\sqrt{w_t}}O_tM_{\sqrt{w_t}}$, the Schatten norm uses $XM_{\sqrt{w_t}}$ and hence the **same original** trace $\operatorname{Tr}[(M_{\sqrt{w_t}}T_mM_{\sqrt{w_t}})^n]$. Disjoint alternatives, original one-slice probabilities, arbitrary label weights and finite-dimensional auxiliary matrices obey the unchanged bounds; the measures $\nu_P$ may also depend on the common label. In particular the actual spacetime smeared bound with $r$ original Majorana rows and (1) is $(\sqrt{18145}/9)^r\prod_i\|f_i\|_{a,1;2,\infty}$.

## Lowering actual electric plaquette couplings

Choose a separate $s_P$ with $0\le s_P<\beta$ for each temporal plaquette. For the physically normalized electric action increment $1-\operatorname{tr} U_P/2$, put
$$
 F_s=\exp\left[\sum_{P\ {\rm temporal}}s_P
                          (1-\operatorname{tr}U_P/2)\right],\qquad
 c_\beta(s)=e^s\,
  \frac{I_1(\beta-s)/(\beta-s)}{I_1(\beta)/\beta},
 \tag{3}
$$
where $I_j$ is the modified Bessel function of the first kind of integer order $j$. The exact same bound holds for $F_s/\prod_P c_\beta(s_P)$, even simultaneously with the central convolutions of (1) applied to the reduced kernels. Indeed the convolution eigenvalue of $e^{b\operatorname{tr}W/2}$ on the irreducible representation of dimension $d\ge1$ is $2 I_d(b)/b$. With the class angle $u$, this follows by integrating $(\sin du)/(d\sin u)$ against normalized Haar $(2/\pi)\sin^2u\,du$, using the cosine integral for $I_j$ and $I_{d-1}-I_{d+1}=2dI_d/b$. In particular the Fourier eigenvalues are strictly positive for $b>0$. For $0<b'\le b$,
$$
 \frac{I_{d+1}(b')}{I_d(b')}\le\frac{I_{d+1}(b)}{I_d(b)} .
$$
To verify this, use $I_d(b)/b^d$ proportional to the integral of $e^{b x}(1-x^2)^{d-1/2}$ on $[-1,1]$. Its logarithmic derivative is the expectation of $x$, whose derivative is its variance, and the Bessel derivative recurrence identifies that logarithmic derivative with $I_{d+1}/I_d$. Thus the positive relative convolution eigenvalue
$$
 e^{s}\frac{I_d(\beta-s)/(\beta-s)}{I_d(\beta)/\beta}
$$
is maximal for $d=1$, where it equals $c_\beta(s)$. After division by (3), the full relative Fourier multiplier is a contraction on the original link space, with operator norm exactly one. It can be inserted for each $D_t$ in the preceding proof.

For $0\le s<\beta$ there is a coupling-independent numerical bound at fixed $s/\beta$:
$$
 c_\beta(s)=
 \frac{\int_0^2e^{-(\beta-s)y}\sqrt{y(2-y)}\,dy}
      {\int_0^2e^{-\beta y}\sqrt{y(2-y)}\,dy}
 \le \left(\frac{\beta}{\beta-s}\right)^{3/2}.                \tag{4}
$$
In the numerator substitute $z=(\beta-s)y/\beta$; its shortened interval and the smaller square root $\sqrt{2-\beta z/(\beta-s)}$ give (4). For any selected $k$ original temporal plaquettes, changing $s_P$ there to $\beta/2$ therefore costs at most $2^{3k/2}$ in the source bound, at arbitrary bare coupling, mass in the transfer interval and volume. If the chosen reduced electric couplings are constant in time, the resulting single physical transfer is positive and its source-free partition is strictly positive. For general time-dependent choices the bound is on the signed ratio. Neither (2) nor (4) requires nonnegativity of the gauge measure conditioned on a temporal plaquette.

## Normalization in all eight electric center-flux sectors

On a spatial three-torus choose for each direction its dual coordinate two-torus. Flipping by $-I$ the spatial links crossing that surface defines a unitary translation on spatial-link wave functions. For $b\in(\mathbb Z/2)^3$ let $J_b$ perform the selected three translations. Every spatial plaquette crosses each closed cut an even number of times. Thus $J_b$ commutes with $v$, with $F_m^{\rm can}$ since the Majorana links are adjoint, and with the componentwise $K$ and the vertex gauge projection. The product law is $J_bJ_{b'}=J_{b+b'}$. Place the matching central twists of (1) in just one temporal slab and write $F_b$ for this *original* temporal-plaquette spectator. Its exact physical insertion is $J_b$ next to $T_m$. For each electric sector $e\in(\mathbb Z/2)^3$ the finite-group character projector and thermal weight are
$$
 P_e=\frac18\sum_{b\in(\mathbb Z/2)^3}(-1)^{e\cdot b}J_b,\qquad
 p_e=\frac{\operatorname{Tr}(P_eT_m^n)}{\operatorname{Tr}T_m^n}
     =\frac18\sum_b(-1)^{e\cdot b}\langle F_b\rangle_m.        \tag{5}
$$
All eight $p_e$ are strictly positive and sum to one. For each component of $e$ equal to one multiply by the fundamental trace of one winding spatial loop in that direction. Their product, times the gauge-singlet Fock vacuum, is a nonzero gauge-invariant square-integrable vector carrying character $e$; it is nonzero on a neighborhood of the identity field. The tensor-product gauge convolution is injective by its strictly positive Fourier eigenvalues. The positive multiplication $A$ is injective by the finite-volume strict positivity of its complete Fock density and spatial Wilson weight. Hence $T_m=AKA$ is strictly positive on every nonzero vector in the physical space, and each nonempty sector has positive trace.

For center-neutral complete sources $O_t$, $P_e$ commutes with every $O_t$. Hölder restricted to the $e$-sector gives
$$
 \left|\frac{\sum_b(-1)^{e\cdot b}\langle F_b O_1\cdots O_n\rangle_m}
                  {\sum_b(-1)^{e\cdot b}\langle F_b\rangle_m}\right|
     \le\prod_t\|O_t\|.                                      \tag{6}
$$
This conditions on the actual signed Wilson electric-sector partition, with no loss as the individual sector weight changes. Choosing another representative of the same closed cut differs by a center-valued periodic vertex gauge transformation and acts identically on the physical Hilbert space. These statements keep the original thermal fermion seam.
