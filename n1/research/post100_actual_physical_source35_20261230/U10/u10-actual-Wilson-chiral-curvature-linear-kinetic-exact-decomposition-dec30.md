# Actual Wilson chiral kinetic: orbital commutator and exact linear clover curvature

Source-only. Distinct refinement of original U13 local Wilson curvature Gårding7a152814. Use actual admitted Wilson half-overlap D on raw SU2 adjoint links, true AP unitary translations, exact H gap and uniform finite local chord cap. This produces a sharp *linear spin-curvature coefficient* with explicit derivative/quadratic errors. It is not a sharp local action estimate yet: lattice Sobolev constants, actual small-cap/energy/leakage and low-mode transfer need independent payment.

Let T_i be actual forward covariant unitary translation (true seam), A_i=T_i-I, w_i=1-(T_i+T_i^*)/2=A_i^*A_i/2, s_i=(T_i−T_i^*)/(2i), W=Σw_i−1, X=W+iΣγ_i s_i. Original Q=X^*X and polar V=X Q^-1/2 give D=(I+V)/2. Exact unitary identity w_i²+s_i²=2w_i yields
 Q=I+Σ_{i<j}(w_i w_j+w_j w_i)+iΣ_i γ_i[W,s_i]+Σ_{i<j} γ_iγ_j[s_i,s_j].
Define spin-scalar positive Q0=I+Σ_{i<j} A_i^* w_j A_i>=I. For any v the orbital residual has EXACT quadratic form
 <v,(w_i w_j+w_j w_i−A_i^*w_j A_i)v>=Re <A_i v,[A_i,w_j]v>,
by expanding A_i w_j v. Thus its bound carries one actual gradient factor, not a bare scalar linear curvature form. Q0−I satisfies <v,(Q0−I)v><=C G(v)², G(v)²=Σ_i||A_i v||², since w_j bounded positive.

Write E=Q−Q0, r_* maximum actual local adjoint plaquette chord, p(x) the maximum chord on a fixed microscopic enlarged neighborhood, and
 P_2(v)=(Σ_x p(x)² |v(x)|²)^1/2
(enlarge neighborhood by another fixed number of links as needed). Every [T_i^ε,T_j^η] is difference of two true nearest 2-step words, a single actual plaquette chord times a unitary shift; reverse paths included. The exact orbital residual as operator is (A_i^*[A_i,w_j]+[A_i,w_j]^*A_i)/2. Consequently actual finite-hop E has ||Ev||<=C P_2(v), ||E||<=C r_*, and orbital quadratic form bounded by C G(v)P_2(v). Here constants fixed incidences/gamma norm, no global volume. Original Q gap >=λ>0.

## Exact square-root linear term and odd cancellation

True resolvent identity R=(Q+t)^-1 =R0−R0 E R0+R0 E R E R0 with R0=(Q0+t)^-1 gives the exact quadratic form
 <v,(sqrt Q−sqrt Q0)v>
 = (1/π) integral_0^∞ sqrt t [<R0v,E R0v>−<E R0v,R E R0v>] dt.
Each integrand justified by actual common finite positive gap and standard scalar sqrt resolvent; no expansion to all orders in E. Let R0v=(1+t)^-1 v+e_t. Spectral calculus of Q0−I>=0 gives
 ||e_t|| <= C(1+t)^-3/2 G(v),
because sqrt λ/(1+t+λ)<=1/(2 sqrt(1+t)). Then the quadratic-resolvent remainder is bounded by C[P_2(v)^2+r_*² G(v)^2] after integrating, using ||E R0v||<=C[(1+t)^-1 P_2(v)+r_*(1+t)^-3/2 G(v)] and ||R||<=C/(1+t). In the linear integrand replacing R0v by (1+t)^-1 v costs after integration <=C[P_2(v) G(v)+r_* G(v)²].

For chiral v (Γv=σv), R0 spin-scalar commutes Γ, so odd term iγ_i[W,s_i] in <R0v,E R0v> vanishes EXACTLY (and in <v,E v>) by Γ parity, not an estimate across chirality. Orbital part contributes the earlier gradient-weighted bound. Using (1/π)∫sqrt t/(1+t)^2 dt=1/2, the leading square-root expectation on chiral v is half the even spin commutator <v,Σγ_iγ_j[s_i,s_j]v> with error <=C[P_2 G+P_2²+r_* G²] (cap fixed r_*<=1 so r_*² absorbed).

## Literal linear clover tensor and its sharp chiral algebra

At each x let L_{ij}^{εη}(x) be the actual ordered plaquette loop comparing T_i^ε T_j^η and their reverse order, both along the same 2-step endpoint. In root gauge representation the commutator output is (L−I) times the actual other ordered transport of v at that common endpoint. Since all these are true actual unitary links, replacing the transported v by v(x) makes error paired with v bounded in total by C P_2(v)G(v), from two-bond telescopes and bounded incidence. On true small cap replace L−I by log L with pointwise error <=C chord², giving total quadratic expectation error CP_2(v)². Using
 [s_i,s_j]=−(1/4)Σ_{ε,η=±1} εη[T_i^ε,T_j^η],
the leading local true adjoint Lie-algebra clover tensor is
 F^cl_{ij}(x)=−(1/4)Σ εη log L_{ij}^{εη}(x),
in the same actual root frame. It is skew-adjoint real so3, not an independent smooth connection. Denote S_cl=Σ_{i<j} γ_iγ_j F^cl_{ij}. Thus
 <v,(sqrt Q−sqrt Q0)v>= (1/2)<v,S_cl v> + error,
 |error|<=C(P_2 G+P_2²+r_* G²)
for true chiral v. The overall sign of F^cl is tied to shift convention and irrelevant to norm estimate.

In Euclidean orthonormal self/anti basis split F^cl into F_i^±=(F_jk±F_i4)/sqrt2 (appropriate cyclic orientation). On a chiral Weyl space, the spin-color Hermitian operator S_cl is unitarily represented by sqrt2 Σ_i σ_i⊗J(F_i^±) up to conventional signs, J the adjoint Hermitian generator of norm |F_i|. Its internal complex dimension6, trace zero, and native quaternionic antiunitary pairs every real eigenvalue. Indeed Pauli trace2, adjoint spin1 generator trace product2 times Euclidean color inner product, so Tr_C S_cl²=8 Σ_i |F_i^±|². Three real eigenvalues counted once per quaternion pair sum to zero and have sum squares4 Σ|F_i|². Therefore max eigenvalue²<= (2/3) sum squares = (8/3) Σ|F_i^±|². This gives the SHARP local algebra norm
 ||S_cl|_{chirality σ}|| <= sqrt(8/3) |F^σ_cl|.
No spectral-continuum approximation or averaging. By exact Jensen over the four clover loops per base face and fixed four corner incidences, Σ_x Σ_{i<j} |F^cl_ij(x)|² <= Σ_actual adjoint faces |log L_p|² <=(1+O(r_*²)) Σ r_p,adj² (same Euclidean Lie norm equals so3 operator norm). Split selfdual and anti orthogonally with no doubling.

Finally if v is exact chiral overlap zero mode, V^*v=−v and X^*=sqrt Q V^*, so Re <v,X^*v>=−<v,sqrt Q v>. W=−I+Σw_i then gives
 G(v)²/2=||v||²−<v,sqrt Q v>.
Since sqrt Q0>=I, use preceding expansion to conclude actual inequality
 G(v)² <= |<v,S_cl v>|+C(P_2(v) G(v)+P_2(v)²+r_* G(v)²)
        <= sqrt(8/3) Σ_x |F^σ_cl(x)| |v(x)|² + C(errors).
All quantities are literal native raw D and v, no pointwise small-field cap beyond original admitted one. This refines the ordinary absolute W0 bound in the linear term, because the leading curvature is genuinely chiral and remaining orbital/odd terms have extra gradient/quadratic cost.

## Scope, not a sharp local action theorem

If a further actual regime supplied r_*→0 on the relevant support, finite local curvature action and negligible tails, then P_2² can be bounded by small curvature cap times local first curvature norm and Sobolev, so the errors might be absorbed relative to G². To obtain a near-sharp energy constant one still needs a sharp asymptotic discrete covariant Sobolev inequality for the actual zero/nearzero vectors (not merely any bounded constant), and actual transfer/localization of opposite NONZERO low modes if attempting to force two chiral energies. The continuum sharp scalar Sobolev C_S=3/(4πsqrt6) would combine with sqrt(8/3) to give 1/(2π), hence continuum localized zero chiral curvature norm ≥2π and both opposite chiralities local energy ≥π² in fundamental Wilson units. That is an ordinary smooth-continuum benchmark only; no use of it as a lattice estimate. Original admitted fixed collar does not make all errors o(1) automatically, and shrinking physical zero-mode leakage previously shown is not necessarily small relative to a² times inverse radius². No actual local sharp topological occurrence, charge-sector pressure or score.
