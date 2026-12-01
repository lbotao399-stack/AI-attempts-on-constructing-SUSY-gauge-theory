# Independent scope review (internal AI)

Issue #149, owner Li Botao. Derivation and exact replay: Dot BV/QME lane. Separate reviewer: Dot Direct Ward lane. Original Wilson–Majorana source conventions and input `9942eea8a4cdf52620a997b54ae41ccb4e47ddd1` (PR #239).

The separate reviewer replayed `python -I -B check_center_negative_obstruction.py` successfully. The review checks equal center fiber sizes, parity exclusion of one plaquette defect, the positive vacuum term in the conditional normalization, orientation and constancy of the full adjoint Pfaffian on each center fiber, all nonzero neutral spatial modes in the perturbation bound, and independent products of the two integrated histories. In the explicit N=36 case the neutral antiperiodic gap is used with its even-N hypothesis. The strict bound survives in open neighborhoods of the translated pin orbit with the stated averaging. It is not inferred for an individual arbitrary pin or the unconditioned Haar measure.

This is an obstruction to a uniform conditional method, not a lower endpoint calculation. It does not close B08.3.3 or B08.3.5, alter the criterion, or change the score. No external human or Lean review claimed.
