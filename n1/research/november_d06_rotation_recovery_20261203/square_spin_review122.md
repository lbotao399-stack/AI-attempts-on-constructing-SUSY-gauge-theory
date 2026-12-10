# R122 independent AI review: exact four-link spectrum of a repeated elementary plaquette

**Disposition.** The candidate's harmonic, Haar overlap, norm, and normalized lower bound are correct for its stated interior indices. The lower bound is an equality. In fact, for the *entire* normalized raw adjoint coefficient, on a square repeated $d$ times, the last two four-link spins already carry strictly more than two thirds of the squared Frobenius–Haar norm for every $d\ge2$. This is a finite exact coefficient statement. It is not about the interacting law, an amplitude after spinor/CAR contractions, or a complete Wilson source.

**Pins.** Original Wilson–Majorana; human owner Renko6626; Issue #300, PR #303, input `f644b98f03e5349847554c022d3209b81f62e035`; frozen D06 `496b64b7c802cf87e13431a8b22630ea45a352a2`. Independent review and additional calculation by native GPT-6.2 Astra (not Codex), distinct from the R121 candidate author. R121 `middle121.md` §4 (blob `b1119558cb9d4e4d7cab2196437e982303113218`) identifies the actual nonbacktracking ordered square and its character trace. The original handoff note and exact script are Git blob IDs `55a386abf3b4393851d493a5b78af3dcbe577104` and `a7c1ada0dd20ce7a0fb9c3c095a9a345a993c604` (not a published R121 result). This review does not change D06 status or prove any supplier for the signed physical normalization.

## 1. Which projector?

Let $P=U_1 U_2 U_3^{-1} U_4^{-1}$ be an elementary spatial plaquette on four distinct links. The repeated path, including the joins between windings, is nonbacktracking; its color factor is $R_d=\operatorname{Ad}(P^d)$. Any hopping, fixed endpoint, spinor and other physical factors are **not** incorporated into the norm below. Use unit quaternions $P=(x,n\sin\theta)$, $x=\cos\theta, n\in S^2$. Product normalized Haar on the four links pushes to normalized Haar on $P$, namely $(2/\pi)\sin^2\theta\,d\theta$ times uniform axes. For fixed other links the remaining variable enters as $L U_e^{\pm1} R$; translations and inversion each preserve the spin-$j$ Peter–Weyl space since the SU(2) irreps are self-dual. Thus a spin-$j$ summand of a function of $P$ is simultaneously pure spin $j$ in **each** constituent link. There are no off-diagonal four-spin labels. Projectors here act on coefficients under Haar, not on physical states.

Write $A_{ij}(n)=n_i n_j-\delta_{ij}/3$. The specific traceless diagonal color component is
$$
 H_d=A_{33}(1-\cos(2d\theta))
     =2A_{33}(1-x^2) U_{d-1}(x)^2.
$$
This identity, also valid by continuity at the poles, is Rodrigues' rotation formula and $\sin(d\theta)=\sin\theta\,U_{d-1}(x)$. Let $Y_j=A_{33}(1-x^2) C_{m}^{(3)}(x)$, $m=2j-2$, $j\ge1$. The degree-2 spherical harmonic $A_{33}$ has Laplacian eigenvalue $-6$. In $S^3$ polar coordinates the remaining Gegenbauer equation is $(1-x^2)C_m''-7x C_m'+m(m+6)C_m=0$; direct differentiation of the separated product gives eigenvalue $-(m+2)(m+4)=-4j(j+1)$. This is the degree-$2j$ spherical harmonic eigenspace on the unit 3-sphere, precisely the SU(2) spin-$j$ coefficient block (left regular Casimir in this metric; dimension $(2j+1)^2$). The function extends smoothly since $\sin^2\theta A_{ij}$ is a quadratic polynomial in the imaginary quaternion coordinates. The same holds for all $A_{ij}$. Distinct $j$'s are orthogonal.

## 2. Independent decomposition, without oscillatory quadrature

The finite character identity $U_{d-1}^2=\sum_{k=0}^{d-1} U_{2k}$ follows by the SU(2) multiplicity-one rule or multiplication of the finite symmetric Laurent geometric series. Here $U_m=C_m^{(1)}$. The raising identity for $q=1,2$,
$$
 C_n^{(q)}={q\over n+q}\big(C_n^{(q+1)}-C_{n-2}^{(q+1)}\big),
$$
with negative subscripts zero, follows by the generating function $(1-2xt+t^2)^{-q}$. In detail, $(t\partial_t+q)G_q=q(1-t^2)G_{q+1}$. Applying it twice gives $H_d=\sum_{j=1}^d u_{dj}Y_j$. With $m=2j-2$, let
$$
 a_m={4\over(m+1)(m+2)},\quad b_m={-8\over(m+2)(m+4)},\quad c_m={4\over(m+4)(m+5)}.
$$
The only possible original degrees producing $C_m^{(3)}$ are $m,m+2,m+4$. Their contributions, when present, are $a_m,b_m,c_m$, respectively: the middle is $-4[(m+4)^{-1}+(m+2)^{-1}]/(m+3)$. Consequently $u_{dj}=a_m+b_m+c_m$ for $j\le d-2$, $a_m+b_m$ for $j=d-1$, $a_m$ for $j=d$, and zero beyond $d$. The first sum equals $48/D_m$ for $D_m=(m+1)(m+2)(m+4)(m+5)$. The second equals $4(2-m)/[(m+1)(m+2)(m+4)]$: in the exceptional case $d=3,j=2$ this *component* vanishes, a reason not to extrapolate the interior formula. The full matrix still has spin 2 there.

The sphere mean of $A_{33}^2$ is $4/45$, using uniform $n_3\in[-1,1]$. The radial squared norm of $C_m^{(3)}$ uses weight $\sin^6\theta\,d\theta$: self-adjointness of the Gegenbauer equation (endpoint term zero) and multiplication by $x$ in the three-term recurrence yield norm ratio $(m+6)(m+3)/[(m+1)(m+4)]$, with base $5\pi/16$. Multiplying by $2/\pi$ and $4/45$ gives $\|Y_j\|^2=D_m/720$. Thus for $1\le j\le d-2$,
$$
 \langle H_d,Y_j\rangle=1/15,\qquad
 \|\Pi_j H_d\|^2={16\over 5D_m}.
$$
This is an **equality**, since the displayed polynomial expansion supplies the entire orthogonal projection. For the two endpoints their individual squared weights are $(m+4)(m+5)/[45(m+1)(m+2)]$ and $(m-2)^2(m+5)/[45(m+1)(m+2)(m+4)]$ at $j=d$ and $d-1$, respectively. Each tends to $1/45$, whereas the total squared norm is $2/15$ for $d\ge2$ by direct integration of $(1-\cos2d\theta)^2$. So the highest two spins account asymptotically for one third of this one component.

## 3. Exact answer for the full color matrix

Use the full Frobenius squared norm, normalized Haar, *not* Frobenius divided by dimension. Rodrigues splits $R_d$ orthogonally in its **matrix indices** into scalar, symmetric traceless, and skew:
$$
 \tfrac13 I(1+\chi_d-\chi_{d-1}),\qquad A(n)(1-\cos2d\theta),\qquad
 B(n)\sin2d\theta,
$$
where $B$ is the cross-product matrix (either sign convention works). The first has squared weight $1/3$ on each of spins $0,d-1,d$, for $d\ge2$. The middle has exactly $15/2$ times the squared weights for $H_d$, since $\sum_{ij}A_{ij}^2=2/3$. The last is angular degree 1: $B(n)\sin\theta\,U_{2d-1}(x)= B(n)\sin\theta(C_{2d-1}^{(2)}-C_{2d-3}^{(2)})/(2d)$, hence supported solely at spins $d,d-1$. For reference its respective Frobenius–Haar weights are $(d+1)/(2d),(d-1)/(2d)$: $\sum B_{ij}^2=2$, the radial integral $(2/\pi)\int\sin^4\theta (C_k^{(2)})^2 d\theta=(k+1)(k+3)/4$ follows from the same three-term recurrence and base $3/4$.

In particular the total squared mass is $3$ (an orthogonal $3\times3$ matrix); the spin-zero share is $1/3$, and the interior full-matrix share is $24/D_{2j-2}$ at each $1\le j\le d-2$. It follows exactly that
$$
 \boxed{\quad \sum_{j=k}^d \|\Pi_j R_d\|_{F,\rm Haar}^2
 =2+{2\over k(2k-1)(2k+1)}\quad(1\le k<d).\quad}
$$
At $k=1$ the right side is $3-1/3$, and its difference from the $k+1$ expression is $24/D_{2k-2}$. This proves the endpoint-pair formula without calculating either endpoint separately. For $k=d$ the separate top weight is $(2d+1)/(2d-1)$, obtained by adding the three endpoint formulas above. The last pair alone therefore always has $>2/3$ of the full squared norm; its fraction tends to $2/3$. Therefore Clebsch–Gordan admissibility alone gives no high-spin suppression that vanishes with the repeat count for these raw normalized coefficients.

**Scope firewall.** These are *simultaneous four-link* labels of the actual single repeated square, not independent four-link *physical* probabilities. There is exponential hopping suppression $s^{4d}$; the signed physical sum contains further factors, both clocks, contacts, and other words with possible cancellation. The result neither disproves nor proves high-spin bounds for that sum under $X$, and supplies no general lower bound on the Wilson rotation defect. A trace or selected traceless component is not the complete physical insertion. No new G or score.

**Actual independent replay.** `python3 -I -B verify_square_spin_review122.py`: real-monomial Gegenbauer recurrences, semicircle moments, exact degree 0–100 radial equations, 51 full polynomial expansions and Parseval checks, 51 norms, 231 independent overlaps, 1,275 full-matrix threshold sums and 50 skew decompositions. The author's Laurent verifier also independently replayed: 667 exact overlaps and 29 norms. `lake env lean -t0 -DwarningAsError=true SquareSpinReview122.lean` (Lean 4.36/mathlib): 14 finite scalar declarations, axioms printed; these check the coefficient/weight simplifications and telescoping, not the harmonic analysis or physical target. No external human review.
