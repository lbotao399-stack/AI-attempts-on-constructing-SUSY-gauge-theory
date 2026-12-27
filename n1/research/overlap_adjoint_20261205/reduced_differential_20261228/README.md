# The leading differential on separated fields

At fixed filtration bound the action induced by the physical charge becomes small after the free pairs cancel. The question is whether different columns can have unrelated leading scales. [First, Theorem 1](First.md#1-statement-of-the-field-comparison) identifies a single normalization from an order-three column. With that normalization the differential converges, in every fixed finite norm, to the derivation
$$
              \delta c=\tfrac12[c,c],\qquad \delta b=[c,b].
$$
Take derivatives before setting $c(0)=0$. The proof uses the nonzero curl and Ward identities with two odd shell operations. It does not require nonvanishing of the chiral pairing or a spectral gap.

[Theorem 2](First.md#5-a-direct-test-on-the-single-target-space) applies this comparison at $N=14$, $n=3$, $c_{\rm ph}=0$, opposite spin $j=0$. Here $w=18$ and $\beta=w+n=21$. The physical associated-graded cohomology in this sector is zero. The incoming and outgoing comparison ranks exhaust the 46 and 15 dimensions of the two nonempty invariant blocks.

[A further consequence](Product.md) gives a quantitative test of the comparison on products. In the free algebra $J_1 X=0$. At a finite normalization level the reduced bilinear map on the same inputs has a component, modulo closed corrections, of size comparable to $|\gamma_l/\zeta_l|$. It tends to zero more slowly than $M^{-4\epsilon}$. The proof uses one linear shell to transfer the nonzero curl bound and then a product Ward estimate. It concerns a separated expansion with fixed profiles.

## Scope

Work on the selected centered separated-field quotient for the massless adjoint overlap construction on four antiperiodic spin axes. Keep the periodic gauge links, trivial center background, all saturations and the original normalization. First take the cutoff limit at fixed period and then the selected period limit. The proof assumes the analytic construction, zero vacuum energy and the seven [pinned inputs](Inputs.md), including their November hypotheses.

The comparison bounds associated-graded cohomology from above. It allows further cancellations. It supplies neither a uniform estimate as the filtration bound grows nor a solution of the general marked contact problem. In particular the individual field top here differs from the first primitive bound in the [bilinear pairing argument](../bilinear_pairing_20261227/README.md).

## Three ways to check the finite statement

* [Hodge test](hodge14.py) with [output](hodge14.txt) tests both the adjoint and the outgoing differential on the middle singlets.
* [Independent AI review](Review.md) includes a [forward-only test](forward.py) with [output](forward.txt). It projects on the middle term using two polynomial spin projectors. A successful modular minor supplies a deterministic rank lower bound in characteristic zero.
* [Cartesian diagrams](Diagrams.md) give [explicit columns and integer elimination](diagrams.py) with [four signed determinants](diagrams.txt). This test needs no modular reduction.

From this directory use Python 3.10 or later with assertions enabled.

```sh
python3 -I -B -W error check.py
python3 -I -B -W error check.py --replay
```

The first command verifies the files, upstream pins and agreement of the three records. The second also repeats the three rank calculations and a small free-product check. Original runs used Python 3.10.12. The finite checks address the comparison algebra. The physical estimates are written arguments in [First](First.md).

## Provenance

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · `overlap-adjoint-20261205` · supplementary analysis for E16.2. Human operator Shaoyang Guo. The manuscript, computations and editorial checks are AI-assisted work by OpenAI Codex GPT-6.3 Astra. The separate internal AI review is from an independent run in the same model family. Its scope is the two field theorems and the forward test. No external human review or formal verification is claimed. The assessment and milestone criteria are unchanged.
