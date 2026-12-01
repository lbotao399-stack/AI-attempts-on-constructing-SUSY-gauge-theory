# Independent AI scope checks and commands

Authoring and reviewing work was separate among OpenAI Codex agents. The requesting collaborator authorized the packet. The two input pins are main 1393f147044ca7e3357b55e805cbdd4beca172c6 and PR 183 at b74549346ffb0ab49cb829d180e1a5911ed7796f.

- The C14 agent checked the independent Gaussian Fourier coefficients, operator norm and half-inverse weights, uniform parameter homotopy, free thermal gap, Wick shear and sitewise source cost in the thermal gap proof. The root agent checked the fixed-rank lowest thermal compression and its exact nonlinear remainder.
- The root agent checked the rare-pulse construction, antiperiodic Fejér packet, high-mode leakage estimate, independence after pulse selection and the Gaussian quadratic estimate of the log-band obstruction. The obstruction is to full operator-norm matching of the quadratic coefficient. It is not a lower-tail or signed-measure obstruction.
- The B08 agent gave the fixed admissible retained-field slope proof. The root agent checked the stationary estimate against the pinned source, local color-singlet cancellation, hybrid gradient estimates, replica Hölder exponents and exact derivative including the local mass mark. The proof covers all fine fields in that conditional law.
- The C15 agent gave the identity-coarse theorem for the actual October kernel. The root agent checked the local path coercivity, deletion of crossing factors with their hidden tag dependencies, conditions for the Ruelle and replica input lemmas and the alternative-kernel density comparison. The curved appendix was checked for support-local flattening, finite occurrence counting, the relative Ruelle bounds, the separate Hessian estimate, and the exact singleton linear terms. Its conclusion holds for the bare first-block curved domain.
- The C15 agent separately checked the application of the conditional slope calculation to the original centered October pin, including the periodic constant-spinor comparison, thermal seam and exact tag-law derivative. The curved case uses the same oriented atom proof and the curved moment and connectivity bounds.
- The C15 agent checked the fixed-degree source result, including the longest-edge minimum-spanning-tree cut, bounded product covariance and cancellation of the independent-group cumulant. The root agent checked the pairing formula by exact rational exterior multiplication.

Run from this directory with Python 3.11.6, NumPy 2.1.3 and SciPy 1.15.2.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -I -B verify_thermal_gap.py
OPENBLAS_NUM_THREADS=1 python3 -I -B verify_gaussian_log_band.py
OPENBLAS_NUM_THREADS=1 python3 -I -B verify_b08_compact_root.py
OPENBLAS_NUM_THREADS=1 python3 -I -B verify_b08_conditional_slope.py
OPENBLAS_NUM_THREADS=1 python3 -I -B verify_october_identity.py
python3 -I -B verify_october_fixed_degrees.py
python3 -I -B verify_october_curved.py
~~~

All seven commands passed. The finite checks include the full thermal inverse reconstruction on a period-two compact field, exact integer curl pulses, the conditional local mass-mark derivative with its lifted Pfaffians, 800 exact tag-deletion cases the two-kernel normalization ratio, 254 exact ordered source coefficients through degree eight, and 47,142 exact curved staircase plaquette identities. The computations do not stand in for the analytic uniformity proofs. No formal score change or Lean certification is claimed.
