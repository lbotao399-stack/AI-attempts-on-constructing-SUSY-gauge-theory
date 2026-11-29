# E07: true side-six Gauss shell, without counting shared links twice

Native source pins, independently SHA-verified in the preserved M5 evidence bundle:
- `e07_AP_G1_augmented_positive_trace/README.md` SHA256 `71c7dffa4c8326929006319b903813582b1b62ee883ddf5e23c7b50cbf44326d`, original N6 AP beta8, same physical Z=Tr(HK)=Tr X^6.
- `e07_AP_G1_true_singlet_band/README.md` SHA256 `b7c314b2a2a3b413b69e2be1b70fffd38acbda85f287b88b397fed101bad0d55`, two spin copies of local SU(2) adjoint, six Fock modes; each exterior copy has spin≤1, hence local highest-weight cap 4 in n=2j units.
- `e07_AP_G1_full_Gauss_static_and_graph/README.md` SHA256 `1a3216a5227def765b43f16810d75dcc4bdfee2c5667a1ebbd6fdf5ab47510cf`, product normalized Wilson heat, q(n)=I_(n+1)(β)/I_1(β).

Take a positive base edge e from x to y=x+e_1. Let F contain the ten other edges touching x or y, let N be their ten other endpoints. On the native cubic side-six torus the induced graph on N has precisely four edges: the perpendicular matching rungs connecting x±e_2 to y±e_2 and x±e_3 to y±e_3. The two axial extreme vertices x−e_1 and y+2e_1−e_1 have no such internal edge. There are 42 unique edges touching N other than F and the four rungs, because each N point has five incident edges other than its parent, giving 50 occurrences = 2·4+42. A direct enumeration checks every torus site and direction. There are squares and immediate collisions: the second layer is not a tree.

At each z∈N, the true singlet condition gives n(parent(z))≤4+Σ_{h∈shell touching z}n_h. The central endpoints give Σ_{f∈F}n_f≥2(n_e−4). Summing the ten new inequalities then yields
    2 Σ_{rungs D} n + Σ_{out S} n ≥ 2 (n_e−24)_+ .
Only this combinatorial constraint carries a 2 on each rung; in the heat product each spatial edge is included once. The shell, F and {e} are disjoint sets of links.

Write B_k(m)=max_{a_1+...+a_k=m}∏_i q(a_i) for integer nonnegative labels, and H=2(L+1−24)_+. By monotonicity of q, the maximum shell product allowed by this necessary constraint is
    Shell(H)=max_{0≤r≤ceil(H/2)} B_4(r) B_42((H−2r)_+).
For fixed total r of rung labels, we can reduce the out label sum to the indicated minimum. An r above ceil(H/2) cannot improve the product: reduce rung labels one by one and keep out labels zero. On any omitted Gauss sector (some n_e≥L+1), the total heat eigenvalue is therefore bounded by
    q(L+1) B_5((L+1−4)_+)² Shell(2(L+1−24)_+).
This strictly improves the disjoint first-star result as soon as L+1>24; it adds nothing when L+1≤24. Actual support may enforce a smaller result: this relaxation keeps the combined inequality and ignores each site's parity/intertwiner details. A tighter finite optimization can keep the individual lower bounds: axial neighbor with parent a contributes B5((a−4)_+); matched lateral neighbors with parent a,b contribute max_c q(c) B4((a−4−c)_+) B4((b−4−c)_+). These factors multiply without sharing heat links, and the two first-star labels can be summed to exactly L+1−4 separately for the maximization by monotonicity. This refinement is optional and has no claimed measured effect.

Apply the inequality to 0≤Z−Z_L=Tr[(I−P_L)KH] on the original physical Gauss Hilbert space. It only shrinks the scalar spectral multiplier; the unheated trace remainder and positive lower normalization still need separate source proof. It does not change H or the true Z, does not prove signed pointwise positivity, and does not provide a cold-uniform cutoff (for fixed L every finite q label tends to 1 as beta increases). No G2 credit.

Replay `python3 -I -B verify.py`: standard-library exact rational Bessel bounds and combinatorial side-six enumeration, including a forced no-improvement check at and below the threshold. Roman labels printed use n=2j, not spin j.

