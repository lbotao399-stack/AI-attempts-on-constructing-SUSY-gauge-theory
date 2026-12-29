# Flat transverse gauge interval with actual accumulated covariance

Ordinary flat interval only, not interacting. Sources:
November PDF 693327be07b624cd7c98344da10f6c6bab533fbb,
§8.3–4 (8.9),(8.13),(8.15)–(8.19), exact primary audit
Native-xi-November-cumulative-linear-pole-free-column-proof-audit-dec28.md,
and Kernels 2defd13a61842e148cf526e84dd05a93ce149c19 §2.
We retain the November complete A0, including its longitudinal term,
at every one-step input. The statement about long composition is ONLY
in the transverse quotient/physical curl.

Fix an actual interval t (fine) to s (coarse) at constant smoothing
order J, R=a_s/a_t product L. Let Q_{s,t} be the composed linear
block, exact centered product box times straight line average,
with multiplier b_R(q)^J e_{i,R}(q_i) and counting adjoint R^-4.
Box composition telescopes by geometric sum, and forward line
composes to one length R; dQ=Q_2d on the corresponding degrees.
Use the actual covariance symbols G_t,G_s and transverse
kernel K_t,K_s from (8.13),(8.15). Away from zero K G v=v
on transverse input v and K q=0. Each original A0 one-step
has exact K_{r+1}A_{r+1,r}=Q_{r,r+1}^* K_r.
Consequently ordered composition C=A_{t,t-1}...A_{s+1,s}
with compatible histories has K_t C=Q_{s,t}^*K_s.
This follows by induction without commuting matrix factors.

Define a direct pole-free representative (alias l, q_l=(p+2πl)/R)
   A^dir_l = R^-4 G_{t,l} f^*_{1,l} K_s + q_l E_l λ_s,
   E_l = b_l^* G_{*,l} / Σ_j |b_j|² G_{*,j},
   λ_s = q_s^* G_s^-1 / ρ_s .
Use same scalar G_* of (8.15), same phase and b_l notation,
ρ_s=q_s^*G_s^-1 q_s. This is the literal direct-interval analogue
of original (8.15); it is NOT claimed the ordered longitudinal
gauge choice. Since q_l^* f^*_{1,l} K_s=0 by linear intertwining,
K_t A^dir=Q_{s,t}^*K_s on punctured real momenta. Thus
C−A^dir valued in im q_t, and d C=d A^dir. All identities of
curl continue to harmonic momentum via analytic kernels.

The analytic estimates for A^dir repeat (8.16)–(8.19).
To check the necessary covariance input rather than insert a
bare constant-order reference, split true output G_s into the
transport of G_t and every interval noise (8.9). Principal
pole s'=R² s_t(p/R) in that transported term has residue
   a_i'=R^-2 |b_0|² |e_{i,0}|² Ghat_{t,i,0}.
Its smooth input remainder and all nonprincipal terms plus
the sums of noise propagated from each age give R_i' uniformly
bounded analytic. This is the original cumulative covariance
bound: nonprincipal b majorant ω_J(l)=Π(1+|l_i|)^−J,
|G_{t,l}|≤C_J R²/(1+|l|)², line |e_{i,l}|≤C R,
counting factor R^-4, and each age noise bound proportional
to square inverse cumulative width, a convergent geometric
sum. Equivalently the tilted true earlier noise carries no
extra pole. The principal input nonzero and positivity of
actual output Ghat' and h0 follow previous actual history
(8.13) with uniform J constants; no new stochastic law.
On smaller fixed complex strip both denominator factors Ghat'
and h0 have uniform positive lower modulus. For the direct
E denominator define S_h=Σ_{l≠0}|b_l|²G_{*,l},
v=|b_0|² Ghat_{*,0}+(s'/R²)S_h.
Same nonprincipal bound S_h=O(R²), principal real positive,
uniform analytic derivatives give nonzero smaller strip.

Writing C_{l,i}=R^-4 b_l^*G_{t,l,i}|e_{i,l}|²/G_{s,i},
the only potentially singular quotient in full A^dir is
(E_l−C_{l,i})/s'. For principal l=0,
   C_0=b_0^-1(1−s'R_i'/Ghat'_i),
   E_0=b_0^-1(1−s'S_h/(R²v)).
Hence quotient regular exactly
   b_0^-1(R_i'/Ghat'_i−S_h/(R²v)).
For nonprincipal both terms directly contain s' with quotient
   b_l^*(G_{*,l}/(R²v)−R^-4G_{t,l,i}|e_{i,l}|²/Ghat'_i).
This is the same pole removal as original (8.16)–(8.18);
no assumption about a single noise κ^-1 in R_i'. Multiplying
the quotient by q_{l,i} q'_* /(Ghat' h0) and adding diagonal
term proves alias bound
   |A^dir_l| ≤ C_J R^-1 ω_J(l)/(1+|l|)
for l≠0 and C_J R^-1 for l=0. With i fine differences
i≤J−2, each inserts C(1+|l|)/R; direct Fourier contour
gives C_J R^-1−i exponential coarse row. The direct curl
and its fixed differences therefore have C_J R^-2−i
for i+1≤J−2, without C_J^K propagation.

At fixed real zero harmonic, direct & ordered analytic curls
coincide by continuation from punctured momenta. Consistent
flat holonomies require actual lifted periodizations in common
frames (gauge color eigenmodes); physical gauge zero-mode
removal for ordinary transverse reference is still the original
choice, not a proof of actual unconditioned sampling.

Application to separated ζ: a one-gauge-line contribution
connecting F in the current to the spin vertex/covariant
derivative can use the transverse direct interval **only after**
the complete first variation (vertex and all covariant
paths/slot endpoints) is gauge invariant. Difference between
A^dir and ordered A0 is an exact linear gradient, so cancellation
is free Ward for that complete sum, not an individual A−spin
graph estimate. Actual normalized gauge-restoration, interacting
curved corrections, joint first-history E/kinetic remainders
and scalar contact transport remain outside this lemma.
