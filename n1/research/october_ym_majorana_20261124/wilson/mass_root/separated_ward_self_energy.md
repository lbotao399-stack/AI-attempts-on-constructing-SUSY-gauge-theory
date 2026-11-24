# Exchange and tadpole in the separated supersymmetry Ward mass

In the [two-projection Ward estimator](separated_point_split_ward_mass.md), contract the two external linear clovers with each other using the full thermal curvature covariance. On their connecting massless gluino line insert the usual one-loop Wilson exchange and tadpole with all **nonzero** internal gluon momenta in Feynman gauge. For $t_N/N\to\tau\in(0,1/2)$ this part of the coefficient of $g^2$ in the projected mass tends to

$$
           c_W=2\int_{[-\pi,\pi)^4}\left(\frac1{2W(q)}+\frac2{D(q)}\right)
                                             \frac{d^4q}{(2\pi)^4}>0.                \tag{1}
$$
The associated contribution to the cancelling bare shift is $-c_W$. This evaluates the specified exchange and tadpole directly in the gauge-invariant projected test. The remaining vertex, nonlinear clover, gauge-weight and exceptional-holonomy contributions to the original integral are outside this subgraph evaluation.

## Finite torus subgraph

Use the thermal external fermion momentum $p$ and periodic internal gluon momentum $q$. Put $G(p)=(W(p)-i\gamma\cdot\sin p)/D(p)$ and $V_i=\sin(p_i+q_i/2)+i\gamma_i\cos(p_i+q_i/2)$. The full inverse-propagator insertion per $g^2$ is

$$
 \Sigma_N(p)=\frac2{N^4}\sum_{q\ne0\ {\rm periodic\ modes}}\frac1{2W(q)}
 \sum_{i=0}^3\left[\frac{\cos p_i-i\gamma_i\sin p_i}{2}-V_iG(p+q)V_i\right].   \tag{2}
$$
The factor two is the adjoint Casimir in the original trace normalization. The first term is half the second hopping derivative; the second term is the ordered product of the two first derivatives. The corresponding change in the gluino line is $-G\Sigma_NG$. This pairing uses no periodic vector potential for the harmonic external clover; the internal Feynman propagator in (2) is defined only off its harmonic mode.

At the comparison momentum $p=0$ the excluded $q=0$ makes (2) regular although $0$ is outside the fermion grid. The vector trace vanishes by $q\mapsto-q$. The [Wilson spin trace](taniguchi_mass.md) gives exactly

$$
             \Sigma_N(0)=c_N I,\qquad
 c_N=\frac2{N^4}\sum_{q\ne0\ {\rm periodic\ modes}}
             \left(\frac1{2W(q)}+\frac2{D(q)}\right)\longrightarrow c_W .          \tag{3}
$$
The singularity at the origin is bounded by $C/|q|^2$, integrable also uniformly in these grid sums by four-dimensional shell counting. For each $i$, a scalar plus one gamma times $G(p+q)$ times the same scalar plus gamma has only scalar and vector Clifford parts. Thus (2), and also $G\Sigma_NG$, have only these two grades. In particular the temporal $T$ projection stays exactly zero for this pair of graphs.

## Remainder estimate for separated projections

Let $h=2\pi/N$ and use principal Euclidean torus norm. On the external thermal grid $|p|\ge h/2$. For $0<r=|p|\le1/4$,

$$
              \|\Sigma_N(p)-c_N I\|\le C r(1+|\log r|).                           \tag{4}
$$
On $|q|\le2r$ the unshifted sum with the two inverse factors costs $O(r)$, and the shifted sum is bounded by the normalized sum of $C|q|^{-2}|q+p|^{-1}$. On $|q|<r/2$ use $|q+p|\ge r/2$. On the remainder use $|q|\ge r/2$ and sum $|q+p|^{-1}$ on the thermal ball of radius $3r$. Four-dimensional shells, including its nearest distance $h/2$, give $Cr$ again. For $|q|>2r$, differentiation in the external shift from zero to $p$ costs $C/|q|^2$ in the gluino line and bounded first hopping derivatives. After the gluon denominator this gives $Cr(1+|\log r|)$. The tadpole derivative costs at most $Cr$ after summation. Uniform boundedness on the rest of the momentum torus follows by separating the two possible singular neighborhoods in (2).

Write $E_N(p)=-G(p)(\Sigma_N(p)-c_N I)G(p)$. Then

$$
          \|E_N(p)\|\le C(1+|\log|p||)/|p|\qquad(0<|p|\le1/4).
$$
At fixed spatial $p=-2\pi n/N$ with $n\in\mathbb Z^3$, its temporal transform at $t_N$ has norm at most $C(1+\log^2 N)$, uniformly also in $n$, by the elementary one-dimensional thermal sum of this majorant. Its **centered time difference** tends to zero for every fixed $n$ and is bounded uniformly in $N,n$. Indeed multiplying by $\sin p_0$ leaves only a logarithmic singularity. Restricting to $|p_0|\le\eta$ therefore costs $C\eta(1+|\log\eta|)+o_N(1)$. On $|p_0|>\eta$, with a smooth cutoff, the finite-grid symbols converge uniformly to the continuous bulk symbol at spatial zero: neighborhoods of $q=0$ and $q=-p$ of radius $\epsilon$ are separated and cost respectively $C_\eta\epsilon^2$ and $C_\eta\epsilon^3$, and the remaining smooth bounded integrands converge uniformly in the Riemann sums. A continuous cutoff function times this limiting symbol is uniformly approximable by a finite trigonometric polynomial. Its thermal Fourier mode $t_N$ vanishes exactly once both $t_N$ and $N-t_N$ exceed the degree. Then take $\eta\downarrow0$.

For this scalar/vector gluino insertion the temporal $S$ row still selects only the spin scalar and the diagonal magnetic gauge curvature. Its contribution is minus the spatial average of $A\delta E_N^{\rm scalar}+(\delta A)E_N^{\rm scalar}$ in time representation, with $A$ from (4) of the [refinement theorem](separated_ward_refinement.md). Multiplying by $N^4$ leaves factors $NA$ and $N\delta A$ for each spatial frequency. For fixed $n$, the first is bounded and $\delta E_N(t_N)\to0$. The second is $O(1/N)$ and $E_N(t_N)$ costs at most $C(1+\log^2N)$. The gauge factors have a polynomial in $|n|$ times $e^{-c_\tau|n|}$ as common summable majorant after the displayed powers of $N$, also for the second term using $(1+\log^2 N)/N\le C$. At $n=0$ use $A=1/N$, $\delta A=0$. Dominated summation proves $N^4\delta s_\gamma[E_N]\to0$.

For the temporal $\chi$ row even the complete insertion obeys $\|G\Sigma_NG\|\le C/D(p)$, with temporal sum bounded by $CN$. Each spatial clover covariance between a magnetic source plane and a sink plane at time $t_N$ is bounded by $C N^{-1}(1+|n|)^C e^{-c_\tau|n|}$. For a magnetic sink use the spatial numerator and the periodic time kernel from the refinement theorem; for an electric sink the numerator has one spatial sine and a centered time derivative of that kernel. The harmonic contribution has the same $N^{-1}$ bound. Thus $|\delta h_\gamma|\le C/N^3$. The tree projected mass $b_N(0)=O(N^{-4})$ and $h_\gamma$ has a strictly positive $N^4$-scaled limit. In the derivative of the two measured equations the remainder contributes

$$
 \delta b_N[E_N]=\frac{\delta s_\gamma[E_N]-b_N(0)\delta h_\gamma[E_N]}{h_\gamma}
                     \longrightarrow0 .
$$
Finally $-G(c_NI)G=c_N\partial_mG$ varies all six entries by the same bare mass shift, so its fitted contribution is $c_N b_N'(0)\to c_W$, proving (1). The [finite diagram replay](verify_ward_self_energy.py) evaluates the full momentum-dependent symbol (2) and the projected response; [the rigorous cubature](ward_mass_quadrature.md) encloses (1) in the normalization of the one-loop bulk Ward mass.
