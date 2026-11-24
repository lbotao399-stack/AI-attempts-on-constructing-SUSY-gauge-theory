# Positive full-time occupation marginals in the signed Wilson ensemble

OpenAI Codex, Wilson agent. Human operator Li Botao, 24 November 2026. Take the original thermal Wilson–Majorana model on a finite periodic spatial lattice, with antiperiodic gluinos in time, $|m|\le1/2592$, and any positive gauge coupling. For any measurable set $A$ of spatial gauge configurations, sample $k$ equally spaced time slices of separation $s\ge1$, where $N_t=ks$, with any initial slice. Let $J$ be the number of these slices whose spatial configuration belongs to $A$. At $s=1$ this uses the entire temporal gauge history of the spatial links. The normalized signed unlifted Wilson measure gives

$$
 \mathbb P_m(J=j)\ge0\quad(0\le j\le k),\qquad
 \sum_{j=0}^k\mathbb P_m(J=j)=1,\qquad
 |\langle f(J)\rangle_m|\le\max_{0\le j\le k}|f(j)| . \tag{1}
$$

All bounds include the negative [physical one-step scalar candidate](../mass_root/physical_one_loop.md) whenever that theorem places the root in the transfer interval. The dimension, coupling, mass, number of sampled slices and volume impose no losses in (1). The observable can, for example, count the number of time slices with a spatial plaquette above a specified curvature threshold anywhere in a prescribed spatial region.

## The generating polynomial in the actual transfer

Use the original normalized positive physical thermal transfer $T_m$ in the [signed canonical representation](../../../stage35_followup_20261124/sources/wilson_source_compatibility.md), including the local gauge projection and the full canonical Fock fiber. Constants relating its trace to the original measure cancel in normalized observables. Let $P_A$ be spatial multiplication by $1_A$. For non-gauge-invariant $A$, at every selected time replace $P_A$ by multiplication by its independently gauge-averaged value inside the physical trace. This has values in $[0,1]$. The replacement applies separately at every selected time because the original time-slice vertex gauge actions are independent, and $1-1_A$ averages to the complementary value. Either description yields a positive contraction $E$ on the physical Hilbert space after compression by the physical projection. Define positive operators

$$
 B=T_m^{s/2}ET_m^{s/2},\qquad A_0=T_m^{s/2}(I-E)T_m^{s/2} .
$$

For $z$ scalar the polynomial $z^J$ equals the product of the $k$ loop-time-ordered weights $(1-1_A)+z1_A$. By the actual thermal transfer identity and cyclicity of the trace,

$$
 \langle z^J\rangle_m
       =\frac{\operatorname{Tr}(A_0+z B)^k}{\operatorname{Tr} T_m^{ks}}. \tag{2}
$$

The denominator is strictly positive. The finite-dimensional Bessis–Moussa–Villani polynomial theorem states that for two positive semidefinite Hermitian matrices all coefficients of $\operatorname{Tr}(A_0+zB)^k$ are nonnegative for every positive integer $k$. This follows from Stahl's proof and the Lieb–Seiringer polynomial equivalence. [Lieb and Seiringer, Theorem 1](https://arxiv.org/abs/math-ph/0210027) · [Stahl, Theorem 1](https://arxiv.org/abs/1107.4875)

Here $T_m^{s/2}$ belongs to the Schatten class of order $2k$ since $\operatorname{Tr}T_m^{ks}<\infty$. Hölder for Schatten ideals puts $A_0,B$ in the class of order $k$. Compress both to an increasing finite-rank exhaustion of the physical Hilbert space. The compressions converge in the class of order $k$ by finite-rank approximation. Telescoping the $k$ factors of each word and applying the same Hölder bound gives convergence of its trace. Each fixed coefficient is a finite sum of such traces and retains its nonnegative sign. At $z=1$, $A_0+B=T_m^s$ gives exact normalization. This proves (1) also on the genuine continuous compact gauge configuration space.

## Same-slice source contractions on all slices

More generally select the same complete gauge-invariant, even one-slice source polynomial at the $k$ translates. Suppose its exact canonical operator $E$ is a positive contraction; in particular one may take $(I+O)/2$ for any Hermitian even local source operator with norm at most one. Use the exact coincident Grassmann-to-canonical map of the model. Its linearity sends the complementary polynomial to $I-E$. Form the scalar obtained by summing over all placements of $j$ copies of the first polynomial among the sampled times and putting its complement at the other $k-j$ times. This full time-ordered source coefficient is exactly the coefficient of $z^j$ in (2). It is nonnegative for every $j$, and the sum of all these coefficients is one. This includes selected gauge-dependent, same-slice composite operators. It requires the true operator effect $0\le E\le I$ and the same effect translated to each of the sampled times. It requires no commutation with $T_m$ or with operators on other slices.

Three independent record values or time-resolved orders cannot be inferred from the two-operator polynomial theorem. For example the positive definite $3\times3$ real transfer with rows $(10,1,5),(1,10,-5),(5,-5,10)$ has positive leading minors $10,99,440$. With three distinct state projections the coefficient of $xyz$ in $\operatorname{Tr}[(\operatorname{diag}(x,y,z)T)^3]$ is $6 T_{12}T_{23}T_{31}=-150$. Finite powers describe the signed occupation pushforward before discarding any of the three labels. Thus even an unordered multi-valued record can retain a negative coefficient for a generic positive transfer. Formula (1) establishes positivity for the stated binary occupation record of the physical Wilson transfer, without an assertion about the full individual spacetime history density.
