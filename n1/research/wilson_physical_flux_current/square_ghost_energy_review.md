# The odd square variation at high electric spin

**Independent review by OpenAI Codex.** Keep the physical Wilson transfer, fixed positive spacings, $\beta\ge4$, signed mass $|m|\le1/2592$, and one elementary spatial square of class angle $\theta$. For a nonzero commuting spinor $\xi$ constant in a neighborhood of this square, let $A_l$ be the exact joint coherent insertion for
$$
 (gl)^{-1}Q_\xi\cos(l\theta),\qquad l\ge2,
$$
using the original [untwisted variation (15)](../stage30_20261124/wilson/ward/current_and_ward.md). Only the local value of the polarization is needed. A time profile can retain its original fermionic spin continuation. The two source orientations are the Hilbert-space insertion $A_l$ and its adjoint.

## Harmonics and nonzero symmetrized spectral weight

The scalar gauge coefficients of this linear gluino polynomial are sums of $l^{-1}X_{e,a}\cos(l\theta)$ times a bounded endpoint spin factor and at most one adjoint link transport. Here $X_{e,a}$ is the original left-invariant link derivative. The derivative divided by $l$ is uniformly bounded: for a fixed normalized generator its class-angle derivative has bounded modulus along a group geodesic, and the derivative of the smooth character polynomial vanishes at a central holonomy. For any chosen square edge, before the optional transport the doubled Peter–Weyl support of the derivative is in $\{l,l-2\}$. A derivative on that edge preserves both representation spaces; a derivative at another edge differentiates only their coefficient matrices. The optional transport shifts the doubled label by at most two. Norm estimates apply to the difference of the two characters together.

At a noncentral holonomy base the plaquette axis at each corner. Varying an incident link pairs this same transported axis with the gluino row at the corner, with the orientation sign of that edge. Transport around the complete plaquette fixes its own axis. Thus the two incident edge contributions there have spinor coefficient proportional to $C(\pm\gamma_i\pm\gamma_j)\xi\sin(l\theta)$ for its two distinct spatial coordinate directions $i,j$. The Euclidean Clifford relation gives $(\pm\gamma_i\pm\gamma_j)^2=2I$. The four corner rows live at distinct sites. The squared norm of the complete original linear row is therefore bounded above and below by positive constants times $\|\xi\|^2\sin^2(l\theta)$, with the same statement at central holonomies by continuity.

In the pinned coherent map, let $a,b$ be the original annihilation and creation coefficient rows embedded in the doubled coefficient space. The two halves have disjoint support, $ab^\dagger=0$. At fixed gauge configuration the canonical coefficient row after the coherent map is, up to its fixed canonical normalization, $aS^{-1/2}+bS^{1/2}$ for the positive half-conjugation matrix $S$. Its squared norm has no cross term because $S^{-1/2}S^{1/2}=I$. Both factors have uniformly bounded norm and inverse on the stated mass interval, so the mapped squared row norm has the same two-sided comparison as the original one. The CAR give the anticommutator of $A_l$ with its adjoint as exactly this scalar squared norm times the identity. The [square excitation estimate](square_review.md) makes $\langle\sin^2(l\theta)\rangle=(1-\langle\cos(2l\theta)\rangle)/2$ tend to $1/2$ uniformly when $l/\beta\to\infty$. Writing $\Omega$ for the fixed-spacing limiting ground vector, the positive denominator
$$
 \|A_l\Omega\|^2+\|A_l^\dagger\Omega\|^2
$$
is thus bounded away from zero at large $l/\beta$. The argument proves this lower bound for the sum. For a general complex polarization it does not imply separate lower bounds on the two summands.

## Lower endpoint for the energy of the actual odd rows

Use the single-edge detachment $B_0$, the relative map $\Phi=B_0^{1/2}B^{-1/2}$, and the incoming and outgoing edge projections of the [sharp square-energy proof](square_review.md). Put $B=vF$. The operator appearing between $\Phi v$ and $\Phi\Omega'$ now equals
$$
 B_0^{-1/2}\,vF[(gl)^{-1}Q_\xi\cos(l\theta)]\,B_0^{-1/2}.
$$
Indeed the coherent source is $F^{-1/2}F[O]F^{-1/2}$ and the scalar $v$ commutes with every slice multiplication. Each ordered one-row Fock term is the bounded angular coefficient times $cF$ or $Fc^\dagger$ with the fixed source factors. After conjugation on the two sides by $F_0^{-1/2}$ its norm is bounded by the detached half-conjugation estimate and $\|F_0^{-1/2}FF_0^{-1/2}\|\le e^C$. The latter relative Fock matrix has doubled degree at most 24 in the selected edge by the exact two-site Grassmann count. The outside matrices and canonical rows are independent of this edge. The magnetic Taylor term of order $k$ has doubled degree at most $k$ and norm at most $e^{-4\beta}(4\beta)^k/k!$. Hence the rule $i+j+k+C_0\ge l$ holds with a fixed $C_0$ (one may take 28), and each complete $k$-row has norm bounded by $C_\xi e^{-4\beta}(4\beta)^k/k!$, independently of $l$. Complex conjugation and reversing row order give the same statements for the adjoint.

Write $s_l=l\log(l/\beta)$ and fix $0<\varepsilon<1$. For a unit physical vector $v$ of energy $a_t E\le(4-\varepsilon)s_l$, split $\Phi v$ at edge label $(1-\delta)l$ for $0<\delta\ll\varepsilon$. The high part has norm at most $\exp[C\beta +a_t E/2-(2-o(1))(1-\delta)s_l]$ by the repeated one-bond bound. For the low part use $\|\Phi v\|\le e^{C\beta}$. On the incoming ground side, $j\le\delta l/3$ and $k\le\delta l/3$ then make every surviving block vanish for large enough $l$; each omitted tail is exponentially small in $s_l$. Taking the supremum over $v$ gives the low-energy spectral projection bound $C_\xi e^{-c_\varepsilon s_l}$ in norm for either odd source vector. It passes through spatial subsequences with continuous spectral cutoffs at a slightly larger threshold, as in the scalar proof.

## Upper endpoint and the spatial Wilson inverse

For the uncharged slice-centered ground vector $\Omega'=G\Omega_{\rm kin}/\sqrt\tau$, consider the inverse-conjugated insertion $F^{-1/2}A_l F^{1/2}$. Its annihilation term has linear canonical factor $F^{-1}cF$, whose matrix on rows is $S^{-1}$; its creation term is the bare $c^\dagger$. An adjoint source again has these two forms with the original coefficients conjugated and the two halves interchanged. The angular coefficients commute with $F$. For any fixed approximation tolerance the [uniform polynomial row approximants](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/wilson_source_locality.md) for $S^{-1}$ are independent of $l$. Reconjugating each row error costs the bounded one-particle half-conjugation norm. The angular rows have uniformly bounded norm, so the final source operator error is uniform in $l$. For a fixed approximant its link shifts have size $l+O(1)$ on the four square links and $O(1)$ elsewhere. The inverse half-step proof of the scalar square therefore bounds its squared exponential energy moment by $\exp[(4+o(1))s_l]$. First take $l/\beta\to\infty$, then let the row approximation error tend to zero. This already proves vanishing absolute spectral mass above $(4+\varepsilon)s_l/a_t$ for the actual sources.

An explicit path truncation gives a stronger error bound. Inverting the factorization of $S$ in pinned Eq. (13) leaves the middle matrix with blocks $2\kappa B_{\rm sp}^{-1}$ and $(2\kappa)^{-1}B_{\rm sp}^T$, where $B_{\rm sp}=I-\kappa\sum_i(T_i+T_i^\dagger)$ is the one-particle spatial Wilson matrix; the two triangular inverse factors have range one. The single inverse admits its Neumann expansion in nearest-neighbor shifts. Truncate at length $n$. Its norm error is at most $(6\kappa)^{n+1}/(1-6\kappa)$, uniformly in all link configurations and volumes. Reconjugation as above gives source error $C_\xi(6\kappa)^{n+1}$, uniformly also in the allowed masses since $\sup6\kappa<1$.

Each retained path term uses at most $n+O(1)$ adjoint-link traversals beyond the four square harmonics. Include the uniformly bounded spin, end-color contraction and coherent row factors in the term. Its total positive doubled-label shift is bounded by $4l+2n+C$, counting a repeated path edge with multiplicity; its support uses at most $n+C$ distinct bonds. The number of possible shift vectors per term is bounded by $e^{C n}(1+l+n)^4$: each extra non-square edge traversed $h\ge1$ times contributes at most $4h+1\le5^h$ possibilities, and each square edge contributes at most $C(1+l+n)$. There are at most $e^{C(n+1)}$ path terms including triangular end factors. On the shell where the maximal input label on one term's support is $j$, the kinetic conjugate $K^{-1/2}D K^{1/2}$ of that term is consequently bounded by
$$
 e^{C(n+1)}(1+l+n)^4
 [1+2(j+l+2n+C)/\beta]^{2l+n+C}.
$$
Outside bonds cancel. The shell norm of $\Omega_{\rm kin}$ is bounded by $\sqrt{n+C}(C\beta)^j/j!$ from the one-bond repeated theorem, since at least one of these finitely many bond labels must equal $j$. For $n\le l$, the bracket at label $j$ costs at most its value at $j=0$ times $e^{Cj}$ after raising it to the indicated power. Summing the shell bounds therefore costs $e^{C'\beta}$. As in the scalar calculation the convergent shell sums justify the domain of the inverse half-step. Summing paths and squaring, one obtains for the reconstructed source approximation $A_{l,n}$
$$
 \log\|V^{-1/2}A_{l,n}\Omega'\|^2
 \le (4l+2n+C)\log[1+2(l+2n+C)/\beta]
       +C(n+\beta+\log(2+l+n)).
$$
The same bound holds for the adjoint approximation obtained from its own row formula. The constants are independent of $n,l,N$ and the allowed mass. For fixed lattice spacing this quadratic estimate passes to the spatial limit by testing the transfer spectrum against $\min(R,x^{-1})$ and then taking $R\to\infty$.

Choose, for example, $n=\lfloor\varepsilon l/16\rfloor$. For $l/\beta$ sufficiently large the right side is at most $(4+\varepsilon/2)s_l$. The approximant's squared upper spectral tail above $(4+\varepsilon)s_l/a_t$ is at most $e^{-\varepsilon s_l/2}$. The actual source differs in norm by at most $C_\xi e^{-c_\varepsilon l}$. Thus the normalized positive spectral measure obtained by summing the measures of $A_l\Omega$ and $A_l^\dagger\Omega$ and dividing by the above positive denominator satisfies
$$
 \Pr\!\left\{a_t E\notin[(4-\varepsilon)s_l,(4+\varepsilon)s_l]\right\}
 \le C_{\xi,\varepsilon}\big(e^{-c_\varepsilon s_l}
                              +e^{-c'_\varepsilon l}\big).
$$
One may use slightly nested energy cutoffs to remove endpoint conventions. This concerns the original, untwisted, *bare variation* in its positive sum of the two adjoint orderings. The two leakage bounds hold absolutely for each orientation separately; concentration of an individually normalized orientation also requires a lower bound on its own norm. Agreement of this leading high-spin energy coefficient with the bosonic square does not establish a conserved odd generator, a supersymmetric multiplet, or a continuum Ward identity.
