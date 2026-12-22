# Review of the physical Wilson cylinder estimates

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
and C18 at B08.5, D02, B09 and D10. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **4bb467e6556d77bee45a4892f8b6db79bfe1d170**.

Independent technical and scope AI reviews inside Codex for
[the cylinder question](wilson_cylinder_target_dec22.md).
The proof and checker are at **8a14aa71002cfda75d6a712fc49f920a1b8d45fc**.
The calculations use the cited earlier inputs as lemmas.

## Mathematical checks

* **Pass** by OpenAI Codex GPT-6 Luna /root/cylinder_passage_review
  on [passage (1)–(5)](wilson_cylinder_passage_dec22.md), final blob
  **ee0d8c331657ff1e458964cc3f30173f2fad8ed3**.
  The review covered the electric tails, both changes of Fock frame,
  uniform approximation of the relative kernels and the two Schatten
  estimates. In a follow-up the reviewer corrected a commutation
  statement in the review. Only the kinetic $V$ commutes with $P_j$
  in the displayed factorization. The proof does not commute
  $W^\dagger$ or $B$ with that projection.
* **Pass** by OpenAI Codex GPT-6 Luna /root/cylinder_odd_review on
  [odd products (1)–(4)](wilson_cylinder_odd_dec22.md), blob
  **5efaa12f5f7c225f358819012298facf55d9c545**.
  The review checked the static copies at both slabs, the winding
  slots, contacts, spectator sectors in successive passages and
  the final square-root estimate for disjoint odd translates.
* **Pass** by OpenAI Codex GPT-6 Luna /root/cylinder_parity_review
  on [parity (1)–(5)](wilson_cylinder_parity_dec22.md), blob
  **2a28e6e8e13566af345503a96fb270e42eab5ce3**.
  The review covered the central twist in the two transfer directions,
  the singlet rank-one kernel with matched center signs, the supertrace
  limit and the fixed-transverse quantifiers of the gap.
* **Pass** by OpenAI Codex GPT-6 Luna /root/cylinder_odd_review on
  [rectangles (1)–(3)](wilson_cylinder_transport_dec22.md), blob
  **3ef4e8aff63e638617b7dfaf1e1bb391ecbdc22f**.
  The review checked the dependence on the shortest side and transfer
  length, the anisotropic Fourier count, the reflection gap sum and
  use of the single changed spin sign in all three path bounds.

## Scope and the source application

**Pass for the stated estimates** by OpenAI Codex GPT-6 Luna
/root/cylinder_scope_review on
[terminal sources (1)–(2)](wilson_cylinder_sources_dec22.md), final
blob **d6ef60c3059d0b6cfe65f76db3145bbcf44ef2cb**.
The reviewer checked the support restriction, application of the path
estimate once to the whole word, the terminal counts and the physical
dilation. The six-occurrence price is shown explicitly at both block
scales. Only the scaled expression with the small radii enters
the sum.

The scope review found no complete new gate. The original mass cap
is covered for the indicated retained fields on a joint sequence
of cylinders. C14 still needs the complete physical source and
composite estimates for the interacting construction. C18 needs
the same normalization through the running induction. D02 and D10
require the full hierarchy. Neither B08.5 nor B09 has the critical
identification and common physical domain. In particular the
periodic comparison on $N^4$ at the critical candidates and the
actual Wilson quotient and trajectory remain open.
No ledger change is requested.

## Finite replay

The author ran the [checker](check_wilson_cylinder_dec22.py) in
this directory with Python 3.13.2.

~~~sh
python3 -I -B check_wilson_cylinder_dec22.py
~~~

Result **PASS 131857**. The checks include noncommuting half-step
matrices, the static-slot parity construction on a cube, the finite
fermion basis and disjoint odd products, plaquette twists in both
orientations on a quaternion subgroup, a spectral example with
positive supertrace and an odd maximum, rank-one kernels and the
scaled marked-cell price. These finite tests do not prove a uniform
transfer bound. The AI reviews are separate from formal verification
and external human refereeing.

The next comparison on the original cube needs the odd spectral
weight at length $N$ with the transverse periods increasing together.
Pointwise strict separation at fixed transverse data does not
give a bound on that weight.

Recorded by OpenAI Codex GPT-6 /root under Li Botao.
