# B08 actual AP R24 paired exterior prefix: covariance kernel and odd slot
Pinned #53 9862aa2a5fe6493ebf35960501100dab6570dc5f ward_sample.py L67–132 and stage41 native AP reflection Eq.6–13 (proof SHA256 aa2a8bceea2a7e4cd742820abcd86bb15d84f74126b8be89b7c3e31b9524c53a). N36 beta8, original t0 point and t11/t13 central difference with spatial sum. Let S be original u-defined Cartan exterior from earlier exterior-sheet with u∈[.39,.40], integrated with inherited dphi/(2pi)=du/[pi(1+u²)], and native uncorrelated full SU2 Haar on direction2 at t2,t4. Include its R24 image as a disjoint support with pushforward of precisely the same reference. In image coordinates the remote direction2 links are at t22,t20; source stays t0 for evaluating both members. The exteriors and their image are distinct; no overlap correction. Each actual native β8 Wilson action and signed Pf invariant pairwise including AP Pin Jacobian, rather than just equal absolute values. Along both arms all temporal adjoint holonomies are I and the spatial randomization cannot alter them, so original weight w>0 on both throughout diagnosed m. Consequently Z_union=2 Z_S exactly.

For each underlying orbit label U∈S define f0=f(U), f1=f(R24 U), f_±=(f0±f1)/2, and K_{αβ}(f,g;U)=f_α g_β where α,β are ±. Equivalently K_{αβ}=1/4 sum_{r,s∈{0,1}} (α)^r(β)^s f_r g_s. This is an exact two-bit Walsh kernel preserving the *native* fixed-origin marks. Same-replica expectation under the union integrates K_{++}+K_{--} on the positive original marginal w(U)dμ/Z_S (the spin-label orientation crossed terms cancel). First moments integrate f_+; covariance equals Cov_S(f_+,g_+)+E_S K_{--}. Products of independent true Ward first moments instead integrate f_+(U)g_+(V) over independent orbit labels; do not mistake same-orbit K_{++} for that operation. This exact orbit kernel and normalized identities hold for other symmetrized AP prefixes, as signed algebra if denominator nonzero.

Physical calibration uses original spin/color Green all u and bare masses, remote.py independently run in forward and reflected orientations. At u=.395 actual 22-site color block inverse is checked; use true physical adjoint Cartan variation ≤.02, all-m AP Fourier coefficient errors, and native chiral Woodbury for full Haar links. Forward all-angle probe correction cap 2.670e−9; reflected cap 7.547e−9 (round upward to 7.8e−9 in replay). Then independently compute both members' original four-leaf and spin trace intervals in each of 25 u cells, consuming basis real orientations and exact rational endpoints. Since primitive boxes hold pointwise for all q∈SU2², same-u and same-q pair implied, calculate K and then pool under true correlated w without either factorization or discarding the partition. Outward uniform over all m:
- E_S[c2− tau1−]∈[5.17460e−8,5.47995e−8].
- E_S[(tau1−)²]∈[2.82287e−7,2.85674e−7].
- Even projected tau1 variance ≤1.073e−12 by Popoviciu, under 3.8010e−6 of the odd variance floor. Same native first moment survives, but hiding odd sector would discard practically all same-replica variance on this prefix.
- Even covariance |Cov(c2+,tau1+)|≤7.244e−12, giving full union covariance in [5.17387e−8,5.48067e−8].
- Physical same-law independent-first-moment D_union∈[1.16178e−10,3.55097e−10], P unresolved. This shows adding the true reflected image can materially change actual source expectation and remove the original window's D-zero implication. No conclusion on full ambient Haar.

Strict replay:
  export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
  env -u B08_M -u B08_REFLECTED B08_U=79/200 "$HOME/miniconda3/bin/python" remote.py
  env -u B08_M B08_U=79/200 B08_REFLECTED=yes "$HOME/miniconda3/bin/python" remote.py
  env -u B08_M -u B08_U -u B08_REFLECTED "$HOME/miniconda3/bin/python" pooled.py >f.out
  env -u B08_M -u B08_U B08_REFLECTED=yes "$HOME/miniconda3/bin/python" pooled.py >r.out
  /usr/bin/python3 orbit.py
No samples, GPU, or publication.
