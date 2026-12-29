# Literal local Wilson overlap axial-density difference: actual changed-link density and discrete divergence
Signed /root/u10_sector. Exact raw overlap D=(1+Γ sign H)/2 in original gauge_weight b48862a87ad76d1e70707bb647f582671a73238f and full operator e0df2c4aea51bad1a8258f4d1d01f2cfa63d50e8, original AP seams, primary Regions/Rotation same hybrid stencils. Uses independently reviewed exact bare action index e534f2... and local relative rank b1313f47... . This is local finite microscopic axial source algebra/estimate, not continuum anomaly or score.

For each actual admitted Wilson endpoint U_i define signed local rank density
  q_i(x)=(1/2)Tr_{spin,color} sign(H_i)_{xx}.
The physical overlap local axial source for real scalar test f is exactly
  ν_f(U_i)=Tr[f Γ(1-D_i)] = −Σ_x f(x) q_i(x),
because Tr_spin Γ=0 on every site and Γ²=1. The sign is opposite the occupied positive-band rank deviation. This is the original finite operator, not a continuum local density guess. Its global sum is rank P_Wilson − dimension/2. At later compatible reference band only global rank equals Wilson on SAME U by Bands(6); do not identify its local diagonal with physical axial density. The physical ν_f above is the literal microscopic overlap.

## 1 Pointwise exact cancellation and localization
Use H_i=Γ(W_i+iγ s_i), H_i²=A_i+B_i as in e534f2, spin-scalar A_i≥λ. Exact resolvent identity at every u≥0:
  R_i=R_{A,i}−R_{A,i}B_iR_{A,i}+R_{A,i}B_iR_{A,i}B_iR_i.
Even on the SINGLE diagonal block x,x, Tr_spin,color of H_i times each of the first two terms vanishes, since R_A spin scalar and the product besides Γ has ≤3 gamma. The site matrices may depend on x and need not commute; taking the spin trace before summing positions is sufficient. Thus
  q_i(x)= (1/π)∫_0^∞ Tr_int [H_iR_{A,i}B_iR_{A,i}B_iR_i]_{xx} du.
Using exact uniform exponentially weighted resolvents on actual gap as b1313f47, both B factors supply true local plaquette chords, fixed finite-hop actual labels. Same two-distance allocation on the loop now pinned at x yields an absolute pointwise bound
  |q_i(x)| ≤ C ∑_p exp(-a dist(x,p)) r_i(p)^2.
Use ab≤(a²+b²)/2 and sum fixed remaining path labels with spare rate; three resolvents integrable over u with (λ+u²)^−3. No global trace assumption or volume factor. Consequently |ν_f(U_i)|≤C∑_p r_i(p)^2 ∑_x |f(x)|exp(-a dist(x,p)), valid for each actual test. This is only a finite quadratic curvature estimate; a continuum truncated anomaly limit cannot follow from this crude absolute bound.

## 2 Literal changed-link decomposition of the local difference
For two actual admitted hybrid endpoints U0,U1 differing precisely in changed links S, telescope the six-factor residual products at x,x. For a differing resolvent use exact inverse difference through the finite-hop ΔA or ΔH². Each resulting term contains one changed finite-hop block ΔK (K=H,A,H² or B), two B-type curvature factors (when ΔB changed, its bound retains one from r0+r1), and three or four resolvents. ΔK vanishes whenever its complete finite read stencil misses S, as literal same link-polynomial kernel; original AP signs unchanged. In a term with nonzero ΔK choose the first actual changed link e in that block's finite complete stencil by fixed deterministic order. Assign the entire exact block difference there, retaining ALL endpoint reads/tests. No one-link intermediate needs its own spectral gap, no arbitrary partial rank integer. If ΔK=0, term zero. For convergent residual loop sums integrate and take real parts termwise (q_i(x) real by selfadjoint sign H), giving real exact coefficients q_{e,x}.
  δq(x)=q_1(x)−q_0(x)=∑_{e∈S}q_{e,x}.
Each q_{e,x} is a sum of the actual signed residual terms with this actual owner. The denominator remains the actual endpoint resolvent; this is not a new independent topological graph.

Quantitative stronger summability:
  ∑_x (1+dist(x,e))^P exp(a_1 dist(x,e)) |q_{e,x}|
       ≤ C_P ∑_p exp(-a_2 dist(e,p))(r_0(p)^2+r_1(p)^2)
for some a_1,a_2>0 fixed and every fixed P. Proof is same actual cyclic loop as b1313f47 with total length D. The assigned e lies in fixed ΔK stencil, x is the diagonal root, p,q each at fixed distance of its B anchor. Each dist(e,x),dist(e,p),dist(e,q)≤D+C. Spend e.g. a/8 of original rate on each of these three, and another a/8 to absorb fixed (1+d(e,x))^P; retain at least a/2 rate for summation. Use U(p)U(q)≤(U(p)^2+U(q)^2)/2 and U=r0+r1. For fixed e,p pin their nearby anchors and sum all remaining loop site labels including diagonal x by the same finite row/column convolution estimate (if x equals an anchor the count is smaller). The number of local anchor positions at e,p is fixed, no torus factor. Noise variable u gives factor at most C(λ+u²)^−3; fourth resolvent uses ≤λ^-1 additional. Take a_1,a_2 smaller than allocated rates. This proves exact absolute owner moment. It also shows sum over e with spare rate yields the localized relative rank estimate rather than merely global cancellation.

## 3 Exact physical local test transport with an explicit divergence
For each actual changed oriented link e pick its prescribed initial endpoint o_e as root (for unoriented representation fix the original order). Put q_e=∑_x q_{e,x}. These q_e are real but not necessarily integer individually; ∑_{e∈S}q_e=∑_x δq(x)=Δrank, the actual whole hybrid integer. Preserve the exact site decomposition and all changed-link memberships. For each x take the deterministic shortest lattice path from x to o_e in a fixed axis order with a fixed shortest-representative tie; scalar site tests periodic, no spin sign attached to this scalar divergence. Let J_{e,ℓ} be sum of q_{e,x} on each oriented elementary edge ℓ of that path, with sign if traversed in reverse, and sum J=Σ_e J_e. Define divergence of an outgoing oriented edge current as outgoing minus incoming at the vertex. Each path has divergence δ_x−δ_{o_e}; empty path gives zero. Hence exact identity
  δq(x)= ∑_{e:o_e=x} q_e + (div J)(x).
For scalar local f, exact finite summation-by-parts:
  ν_f(U_1)−ν_f(U_0)=−∑_e f(o_e)q_e +∑_{oriented positive ℓ=(z,z+μ)} [f(z+μ)−f(z)] J_ℓ.
No approximation or arbitrary choice of global integer distribution. The current depends on deterministic path choice (only divergence fixed); it is an exact accounting current of the relative density, not asserted equal to the original physical Noether current.

Every path length equals d(x,o_e) and each visited edge stays within that distance of o_e, so
  Σ_ℓ exp(a_3 dist(ℓ,o_e))(1+dist(ℓ,o_e))^P |J_{e,ℓ}|
       ≤ Σ_x d(x,o_e)e^{a_3 d(x,o_e)}(1+d(x,o_e))^P |q_{e,x}|
       ≤ C_P Σ_p e^-a_2 dist(e,p)(r0²+r1²)
by §2 with lower a_3 and one extra fixed moment. Therefore distinct changed regions can sum this current and root-density accounting with the same actual local quadratic endpoint ledger, spare rate no volume multiplicity. For physical slow test f(a x), each edge difference ≤a sup|∂ f| on its actual path (or finite difference directly if not smooth); this does not by itself overcome the total coefficient scale.

Use with exact physical local axial variation only at microscopic same overlap D, or as auxiliary rank ledger for later actual same-U Wilson/reference ranks. The root q_e is not assigned independently of the actual local density, not a local integer monopole, and not necessarily suppressed by physical hard energy for each e. The earlier actual rank-amount owner energy estimate controls whole rank changes, not each signed q_e absolute after cancellations, unless same complete owner weighted curvature split supplied. No claim that this physical accounting current gives continuum axial anomaly, phase-blind scalar, sharp topological susceptibility, or U12 completion. No score.
