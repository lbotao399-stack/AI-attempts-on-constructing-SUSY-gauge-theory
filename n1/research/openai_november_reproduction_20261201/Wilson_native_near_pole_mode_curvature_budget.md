# A genuine near-pole native Wilson mode requires mode-weighted fine curvature

This is a pointwise necessary test on the complete original nearest-neighbor Wilson operator, on arbitrary actual compact \(SU(2)\) link fields with periodic spatial and AP temporal spin structure. It uses the given mass and original operator and is independent of any frozen chart or weak-coupling surrogate. It puts a sharper obstruction on almost-flat generated modes than a bare \(O(m^2)\) Weyl perturbation test does. It is not a claim about typical ambient coarse fields or the existence of a near-pole mode.

Let \(T_\mu\) be the original unitary covariant forward shift, including the exact AP seam in time, and write
\[
 W_\mu=I-(T_\mu+T_\mu^\dagger)/2,\quad
 S_\mu=(T_\mu-T_\mu^\dagger)/(2i),\quad
 W=\sum_\mu W_\mu,\quad K=\sum_\mu\gamma_\mu S_\mu,\quad
 \delta_\mu=I-T_\mu .
\]
The original dimensionless Wilson action at real mass \(m\) is \(D=m+W+iK\) up to reversing all kinetic orientation conventions consistently; \(W\ge0\), \(2W_\mu=\delta_\mu^\dagger\delta_\mu\), and \(S_\mu^2=2W_\mu-W_\mu^2\) exactly. There is no spatial or temporal projection. For a unit vector \(\psi\) suppose \(\|D\psi\|\le\epsilon\); this includes an actual eigenvector of \(H=\gamma_5D\) with \(|\lambda|\le\epsilon\). At \(m=-\mu,\ 0<\mu\le1/2\), the exact real linear relation gives
\[
 |\langle W\rangle_\psi-\mu|
 =|\operatorname{Re}\langle\psi,D\psi\rangle|\le\epsilon .
\]
Also \(D^\dagger D=(m+W)^2+K^2+i[W,K]\). On expanding using all original gamma cross terms,
\[
 \|D\psi\|^2=\mu^2+2(1-\mu)\langle W\rangle_\psi
  +\sum_{\rho<\sigma}\langle\{W_\rho,W_\sigma\}\rangle_\psi
  +\sum_{\rho<\sigma}\langle\gamma_\rho\gamma_\sigma[S_\rho,S_\sigma]\rangle_\psi
  +\langle i[W,K]\rangle_\psi .
\]
Do not drop the Wilson anticommutators as positive: in a genuinely curved field \(W_\rho,W_\sigma\) need not commute. Instead, their exact ordered factorization gives
\[
 \langle\{W_\rho,W_\sigma\}\rangle_\psi
 =\operatorname{Re}\langle\delta_\rho\psi, W_\sigma\delta_\rho\psi+
                           [\delta_\rho,W_\sigma]\psi\rangle
 \ge-\|\delta_\rho\psi\|\,\|[\delta_\rho,W_\sigma]\psi\|.
\]
Thus a computable actual commutator budget is
\[
 \mathfrak R(\psi)=\sum_{\rho<\sigma}\|[S_\rho,S_\sigma]\psi\|
 +\sum_{\rho,\sigma}\|[W_\rho,S_\sigma]\psi\|
 +\sum_{\rho<\sigma}\|\delta_\rho\psi\|\,\|[\delta_\rho,W_\sigma]\psi\|.
\]
It satisfies the necessary inequality
\[
 \boxed{\quad \mathfrak R(\psi)\ge
    2\mu-\mu^2-2(1-\mu)\epsilon-\epsilon^2 .\quad}
\]
In particular \(\mathfrak R(\psi)\ge\mu\) whenever \(\epsilon\le\mu/8\). The actual \(\gamma_5D\) eigenvector has \(\langle W\rangle=\mu+\lambda\langle\gamma_5\rangle\), so the same proof is compatible with exact physical mass-slope and chirality data, rather than a new tuning definition.

## Interpret it in terms of actual Wilson plaquettes and the mode

Let
\[
 R_{\rm plaq}(\psi)^2=\sum_{\rho<\sigma}\sum_{s,t=\pm1}
 \|[T_\rho^s,T_\sigma^t]\psi\|^2 .
\]
A term is precisely the adjoint oriented elementary plaquette defect acting on the transported vector at the corresponding endpoint (times a unitary shift). The AP seam signs cancel as a flat spin structure around each local elementary square; the curvature term is the true gauge one, including squares crossing the seam. The expansions of \([S_\rho,S_\sigma]\), \([W_\rho,S_\sigma]\) use weights of absolute value \(1/4\) on the four such commutators. The ordered \([\delta_\rho,W_\sigma]\) uses the two commutators with \(s=+1\) at weights \(1/2\), and \(\|\delta_\rho\psi\|\le2\). Thus \(\mathfrak R(\psi)\le2\sqrt{24} R_{\rm plaq}(\psi)<10 R_{\rm plaq}(\psi)\). A true \(\epsilon\le\mu/8\) candidate needs
\[
 R_{\rm plaq}(\psi)\ge\mu/10 .
\]
This is a mode-weighted squared sum: it can be checked on the exact native resonant packet, and a rough plaquette elsewhere is not sufficient. As a crude consequence, a configuration with all actual adjoint plaquette defects below \(\mu/50\) has no such mode, since \(R_{\rm plaq}\le\sqrt{24}\sup\|\operatorname{Ad}U_\square-I\|\) for a unit vector. The obstruction is on the bare log-pole scale \(\mu\asymp1/\log N\), so a proposed \(1/N\) physical band drawn solely from too-flat modes fails even if the standalone literal curvature Gram is generically nondegenerate.

The diagnostic may be combined without changing the true full signed normalization with the original invariant spectral event and the literal curved source frame. The proof is pointwise and gives no positive full-law occupancy of enough curvature **on the actual mode**, nor a chiral-clock support lower bound or sign control for the complementary current. The true RG task is to bridge those same-history spectral-and-source tests, not merely detect nonzero standalone plaquettes.

Shared exact replay `check_Wilson_native_mode_curvature_and_rank_budget.mjs` passed 324,844 finite-field and integer identities, including true adjoint Wilson shifts, both AP seam orderings, ordered curvature anticommutator and full expansion, and the rank/site translation budget on exact translation orbits. These are algebraic checks, not ambient occupancy sampling.
Independent audit checked the complete Wilson D†D commutator identity and the elementary loop AP cancellations.