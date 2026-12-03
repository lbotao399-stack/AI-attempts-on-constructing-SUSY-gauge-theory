# Eight spin-color rows at the assessed lower endpoint

Li Botao with OpenAI Codex, Wilson–Majorana B08/C14. At $N=36$ and $a=1/2592$ take the original thermal spin structure and the full four-dimensional covariant Wilson term $W=\operatorname{Re}D_0$, without its spin copies. On every gauge field

$$
 \operatorname{rank}_{\rm color,sites}\mathbf1_{[0,5a/4]}(W)\le2 .
                                                                    \tag{1}
$$

There are flat fields attaining rank two. For every real $m\ge-a$, all signs of the original Pfaffian of $C D_m$ are carried by a skew matrix of size at most eight. The complementary Dirac matrix has Hermitian part at least $a/4$ and its normalized Pfaffian is strictly positive. The split is fieldwise and can be held fixed as the bare mass varies.

## Odd temporal winding

For normalized scalar nearest-neighbor shifts on the free periodic one-dimensional lattice, let $K_{\rm per}(u)$ and $K_{\rm AP}(u)$ denote the traces of the heat operators of $1-(T+T^\dagger)/2$ in the periodic and antiperiodic spin structures. Here $u>0$ is heat time. In the Wilson expansion of $\operatorname{Tr}\exp(-uW)$ each closed walk has positive scalar weight times the adjoint color trace and its physical temporal seam sign. An even-winding trace is at most three. An odd-winding contribution is minus a trace in $SO(3)$, bounded above by one since each rotation has trace $1+2\cos\theta$. On the free four-torus the even and odd total scalar weights are the half sum and half difference of the periodic and temporal-antiperiodic heat traces. The four commuting free shifts factor, giving

$$
 \operatorname{Tr}_{\rm color,sites} e^{-uW}
 \le K_{\rm per}(u)^3\big[2K_{\rm per}(u)+K_{\rm AP}(u)\big].          \tag{2}
$$

For flat links with a single fundamental time holonomy $i\sigma_3$ and trivial spatial holonomies, equality holds term by term. Every odd temporal winding sees an adjoint rotation by $\pi$, and every even winding sees identity. The two transverse color components have covariantly constant sections with the original antiperiodic sign, giving two exact zero modes. The third color retains the antiperiodic scalar spectrum.

Use $u=576$. In the periodic heat trace, the centered momenta are $2\pi j/36$ with $36$ representatives. For $|j|\le9$ the lower sine chord on $[0,\pi/4]$ gives $1-\cos(2\pi j/36)\ge16j^2/36^2$. The other seventeen terms have deficit at least one. For the antiperiodic half-grid the two nearest momenta have deficit at least $19/(4\cdot36^2)$ by $1-\cos x\ge x^2/2-x^4/24$ at $x=\pi/36$, using $157/50<\pi<22/7$. The next sixteen half-grid terms have $3/2\le |j+1/2|\le9$, and the other eighteen have deficit at least one. Hence

$$
 \begin{aligned}
 K_{\rm per}(576)&\le1+2/(e^{64/9}-1)+17e^{-576}<501/500,\\
 K_{\rm AP}(576)&\le2e^{-19/9}+16e^{-16}+18e^{-576}<49/200 .
 \end{aligned}
$$

Since $576(5a/4)=5/18$, the heat bound on the count in (1) is strictly less than

$$
 \frac{1321}{1000}\left(\frac{501}{500}\right)^3
 \left(2\frac{501}{500}+\frac{49}{200}\right)<3 .
$$

The [rational replay][check] bounds each exponential by its Taylor series or a geometric upper bound on the series remainder. This proves (1).

## Signed current and mass dependence

Include the spin identity in the projector in (1). The retained dimension is at most eight out of $12\cdot36^4$. The fast Hermitian part at $m=-a$ is at least $5a/4-a=a/4$. The [charge-preserving Schur factorization and source shift][boxes] now apply at every field, including singular retained matrices. For an original two-row current reading the undivided answer is the sum of the fast contraction times the retained Pfaffian and the retained two-row complementary Pfaffian on the shifted rows, both times the same positive fast factor and with the original source ordering. In particular this evaluation uses Pfaffians of order at most eight and complementary minors of order at most six after the fast solves. Their signed gauge average remains to be evaluated.

One can also bound the total multiplicity of zeros of the *unintegrated* Pfaffian in the complex half-plane $\operatorname{Re}m\ge-a$. In a unitary Schur triangularization of $D_0$ each diagonal entry is an eigenvalue with real part the expectation of $W$ in that basis vector. Scalar Jensen for $x\mapsto e^{-576x}$ and (2), now with four spin components, give

$$
 \#\{\lambda\in\operatorname{spec}D_0:\operatorname{Re}\lambda\le a\}
 \le 4 e^{2/9}(501/500)^3\,[2(501/500)+49/200]<12 .
$$

This counts algebraic multiplicities, also for nondiagonalizable $D_0$. Since the determinant polynomial equals the square of the normalized Pfaffian polynomial, every zero multiplicity is even for the determinant. Thus there are at most five Pfaffian zeros, counted with multiplicity, in the stated mass half-plane for any one field. The spacetime projector depends on $W$ alone, so the fast inverse is holomorphic on an open neighborhood of this half-plane at the fixed cutoff. The zeros of the integrated signed partition are a distinct question.

[boxes]: local_fast_pfaffian.md
[check]: verify_thermal_color_rank.py
