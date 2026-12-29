# Quadratic BF operators and the two physical charge coefficients

December 29, 2026 · [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305#issuecomment-8143826656)
· `overlap-adjoint-20261205` · E12.2 · research only

Input `2017d6495cf2143728cb21b9aa31bc0c0f43b99e` on main. Human operator
Li Botao. Written derivations, implementation and internal checks by
OpenAI Codex GPT-6 /root. Separate scientific review pending.

**Question.** The earlier signed bridge controls the weak coefficient of
$q_-O_{++++}$ on the current curl. Does the current itself give the next
BF arrow in the *same* physical reading, and what is the entire two-letter
test at arbitrary derivative order?

* [Physical result](physical.md). Under the inherited original overlap
  hypotheses the curvature, current and scalar form a free translation
  module in the separated quotient. In the fixed conversion both the curl
  and gradient coefficients equal $-g^2/(32\pi^2)$ times their respective
  BK arrows to relative $o(1)$. Equation (7) gives the error on any fixed
  number of separated labeled slots.
* [Quadratic classification](quadratic.md). The relative tree kernel has
  four generators over the two translations. The shifted one-loop action
  gives a Koszul complex with a precise distinction between the formal and
  localized cohomologies.
* [Pure curvature jets](curvature_jets.md). All pure curvature tree classes
  are polynomials in derivatives of the square. Every nonconstant one
  has a nonzero first differential, including nonlinear jet expressions.
* [Fans and collisions](fans.md). A beta recursion evaluates all positive
  orders of the pure BF fans. The two-loop marked product on quadratic
  inputs terminates there. Its value on two curvature squares includes
  both a cubic and a Hessian correction. Equivariance and the lower-order
  product fix the second correction on the entire closed pair sector.

The last three results are in the formal holomorphic theory. There is no
identification of its marked product with the physical coincident-source
prescription here. E12.2 still needs the physical action, mixing and
contact estimates beyond this sector. E07.2, E08.2 and E10.2 receive no
new full-source estimate. No grade change is requested.

## Sources

[Source pins](sources.txt) lists 16 repository inputs. Its single-token
lines specify the commit for the following paths, relative to `n1/research`.
The historical benchmark is read at its #946 commit. In the papers below
numbers refer to the indicated PDF version, which can differ from the
repository TeX sources used in the earlier work.

* BK, Budzik and Kulp, [arXiv:2512.07771v3](https://arxiv.org/pdf/2512.07771v3),
  (3.7)–(3.14), §3.2 and Appendix B. PDF SHA-256
  `8cf7382abaf5d09600e58d3f66446429f1775c40cc54089fecd3132830f30e85`.
* LLC, Li, Liu and Chang, [arXiv:2611.24160v2](https://arxiv.org/pdf/2611.24160v2),
  §§2–6, 8 and Appendix A. PDF SHA-256
  `7790d820b59d38c6bb87b08cff65d584a1c3b4ece901eb824e7147ad9b3453ac`.
* The [original pure SYM analysis](https://arxiv.org/abs/2306.01039) and
  the owner's [fan tests](https://github.com/lbotao399-stack/quantum-lifts-results/blob/main/algorithms/pure_jet_orders_20261205/FANS.md)
  motivate the choice of sector and tests. All numerical coefficients here
  come from the stated pure BF field content, propagator, graph kernels
  and physical conversion.

## Reproduction

From this directory in a checkout with the pinned Git history, run

```sh
python3 -I -B -W error check_bridge.py
python3 -I -B -W error check_bf.py
```

Python 3.12.14, standard library only. The first check gives 157 assertions
on the Git sources, Cartesian covariances, derivative ranks through degree
20 and signed Laurent monomials. The second gives 13,094, including the
two triangle methods through total degree 10, all three quadratic tree
ranks through degree 8, the full invariant input sector of weight at most
5, curvature polynomials through weight 7 and 240 translated product
pairs. The methods are in [pure_bf.py](pure_bf.py), [fans.py](fans.py),
[marked.py](marked.py) and [marked_two.py](marked_two.py).
The respective stdout SHA-256 values are
`4913678c586d07f420893c729cf56f412202156f034705a11f4b0c3593e032b9` and
`56a804dae70cbd45779c838f0561e7e55c2d90d4b074cd18b798ff0a5741215d`.

With the pinned Lean 4.19.0 and mathlib environment of the sibling XuGap
project already prepared, run

```sh
here=$PWD
cd ../mass_gap_formal_20261227
lake env lean -j1 --trust=0 -DwarningAsError=true -R "$here" "$here/JetBridge.lean"
```

[JetBridge.lean](JetBridge.lean) checks the polynomial kernel and cokernel
calculation, the nonzero coefficient left by the second spin-row test and
the two normalizations, including their exact equality criterion. All
seven reports use only `propext`, `Classical.choice` and `Quot.sound`.
It neither imports a mass-gap theorem nor changes the XuGap project.
The physical estimates, invariant theory, integral transforms and
limit arguments are written proofs outside this Lean file.
