# Uniform comparison of the physical Wilson thermal density and time correlations

In the [negative Wilson interval](joint_spatial_plaquette_caps.md) use the original physical transfer $T_m$ and the positive spatial-box comparison transfer $T_{\rm aux}$ from the [negative-gap proof](rare_spatial_boxes_negative_gap.md). Put both on the same Gauss-invariant Hilbert space in their electric presentation. Let $n\ge3$ be the time period, $M=N^3$ the number of spatial sites, $d$ the chosen spatial Neumann threshold, and $L$ its box length. For $* =m,{\rm aux}$ write $\rho_*=T_*^n/\operatorname{Tr}T_*^n$. The quantum relative entropy in this common representation and the trace-norm distance obey
$$
  D(\rho_m\|\rho_{\rm aux})\le C_\eta ndM e^{-c_\eta L^3},
  \qquad \|\rho_m-\rho_{\rm aux}\|_1\le
                         (2C_\eta ndM e^{-c_\eta L^3})^{1/2}.       \tag{1}
$$
Here $\eta>0$ is the retained fraction of the spatial gap, $m+d\ge\eta d$. The bounds include all bounded operators of the full physical space, with no restriction to a finite set of gauge or fermion coordinates.

**Logarithms.** The positive-coherent-density comparison and electric conjugation give $e^{-12dM}T_{\rm aux}\le T_m\le T_{\rm aux}$. The logarithm is operator monotone on positive operators. Applied first with a positive scalar regularization, and then by the spectral theorem on their form domains, it bounds the difference of their logarithmic forms between $-12dM I$ and zero. Strict positivity in the sense of trivial kernel follows from the positive electric convolution and the spatial Fock factors at fixed cutoff. The trace of $T_m^n|\log T_m|$ is finite, since $n>2$ and $T_m^2$ is trace class. The preceding two-sided form bound thus also makes the expectation of $\log T_{\rm aux}$ finite. The defining expression for entropy gives
$$
 D(\rho_m\|\rho_{\rm aux})=
     n\operatorname{Tr}[\rho_m(\log T_m-\log T_{\rm aux})]
       +\log( Z_{\rm aux}/Z_m)
     \le\log(Z_{\rm aux}/Z_m).
$$
The rare-box vacuum comparison (7) gives the first bound and the quantum Pinsker inequality gives the second.

**Separated times on the whole physical space.** At integer gaps $n_j>0$ with sum $n$, let $t_j=n_j/n$. For the same bounded physical intertwiners $O_j$ within the neutral Hilbert space in the electric representation, trace Hölder and a telescoping sum give
$$
 \left|\operatorname{Tr}\prod_j(\rho_m^{t_j}O_j)-
        \operatorname{Tr}\prod_j(\rho_{\rm aux}^{t_j}O_j)\right|
 \le \left(\prod_j\|O_j\|\right)
                      \sum_j\|\rho_m-\rho_{\rm aux}\|_1^{t_j}.
$$
Indeed $\|\rho_*^{t}\|_{1/t}=1$; the power inequality
$\|A^t-B^t\|_{1/t}\le\|A-B\|_1^t$ for positive trace-class $A,B$ and $0<t\le1$ follows from Ando's inequality for the operator-monotone function $x^t$ and unitarily invariant norms. Finite-rank compression and approximation yield the same Schatten inequality on the physical space. At fixed positive time fractions, finitely many operators of any fixed polynomial growth in $N$ are allowed by (1) on the cubic logarithmic trajectory. The operator representatives must be the same on both sides; an action-dependent conversion from a path insertion to its electric representative has to be compared separately.

**Zero temperature.** At each fixed spatial cutoff let $\Lambda_m,\Lambda_{\rm aux}$ be the two top eigenvalues. Let $P_m$ project onto the entire original ground space. Taking $n$th roots of the rare-box vacuum comparison gives $\Lambda_m/\Lambda_{\rm aux}\ge e^{-C_\eta dM e^{-c_\eta L^3}}$. For every unit $v$ in the range of $P_m$, transfer order gives $\langle v,T_{\rm aux}v\rangle\ge\Lambda_m$. Consequently for every fine-energy threshold $u>0$ the spectral weight of this original ground vector in the auxiliary states with energy more than $u$ above the auxiliary ground is at most
$$
 \frac{1-\Lambda_m/\Lambda_{\rm aux}}{1-e^{-u}}
       \le \frac{C_\eta dM e^{-c_\eta L^3}}{1-e^{-u}}.
$$
This includes $u$ equal to any fixed positive physical energy times the fine spacing. It applies to each ground vector regardless of ground multiplicity and without an assumed physical gap in the even sector. Equations (1) and the ground estimate concern the small negative mass window that has diverging odd physical energy.

**All integer gaps and the original coherent insertions.** Write $u_N=C_\eta dM e^{-c_\eta L^3}$. The [Schatten comparison and entropy calculation](thermal_state_rare_box_comparison_review.md) proves
$$
 D(\rho_{\rm aux}\|\rho_m)\le n u_N,\qquad
 \|T_{\rm aux}-T_m\|_{S_n}\le
       u_N(\operatorname{Tr}T_{\rm aux}^n)^{1/n}.
$$
It follows that every common bounded neutral operator word with arbitrary nonnegative integer gaps of total length $n$ has normalized error at most $2\min(1,nu_N)\prod_j\|O_j\|$. This includes the trace-distance estimate $2\min(1,nu_N)$ on one slice. If $k$ slices instead carry their respective action-dependent coherent multipliers, equal on a good slice and of common fiber norm at most $C_j$, the error is at most $(2nu_N+2kM e^{-c_\eta L^3})\prod_j C_j$. Original gluinos on a coincident slice use their complete joint coherent map. The [kinematic comparison](kinematic_rare_box_transfer.md) places the corresponding operator norm and integer-time transfer bounds on every color type with one common physical normalization.
