# Actual smooth four-dimensional magnetic reference Dirac floor

The reference charged Dirac operator on the product of two magnetic tori is treated with its actual seams, normalized Haar measures and smooth cover. The 35 new Lean modules formalize:

- Actual Fourier Landau slices, ground frames, normalized Hilbert projection and product tensor kernel; the joint positive-flux ground frame has rank mn in spin slot 0.
- Covariant cover derivatives and periodic/magnetic seams, actual rectangular and four-coordinate Green identities, Hermitian gamma actions, and integrated anticommutator cancellation for every C² cover spinor.
- Full positive-flux floor on the orthogonal complement of the actual common projection: min(4πm,4πn) times squared Haar complement norm bounded by the full Dirac energy. Every slice domain, integral, seam and projection identity is derived within the proof.
- The opposite-flux floor by explicit REAL-linear Majorana isometry and conjugation of the same physical seams and Dirac operator, with the ground projection transferred to spin slot 3.

The proofs are for the smooth continuum reference operator, not the original sampled interacting overlap operator. Neutral-sector floor, perturbation/sampling in the native lattice, native missing columns, compensated same-source A/P comparison and physical nonvanishing remain separate, with no H1/U1 or score credit.

Root independently replayed 53 actual source modules: 183 new audited declarations and 76 previously checked declarations in 18 exact source-pinned modules. Independent mathematical source reviews accepted actual positive and negative physical floors under the stated smooth-cover conditions. All axiom audits used only the standard three axioms.

To reproduce, build the pinned donor in ../mass_gap_formal_20261227 and run `python3 verify.py --project ../mass_gap_formal_20261227`. It replays actual separate imports with trust level zero.
