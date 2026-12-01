# Exact physical-link tools for the original Wilson mass cap

These two independent tools keep the original Wilson–Majorana normalization and antiperiodic thermal prescription. The first [excises one actual relative Pfaffian collar](positive_cofactor_collar.md) by a positive conditional correction preserving the complete original grouped polynomial observables exactly. The second bounds [local Casimir moments in the original physical thermal trace](physical_local_casimir_moments.md) using a [finite-link auxiliary cut](finite_mass_link_cut_gate.md) with unchanged Gauss projection. The cut is only a comparison proof and is not substituted for the original observables.

Replays from this directory:
```sh
python -I -B verify_positive_cofactor_collar.py
python -I -B verify_finite_mass_link_cut.py
python -I -B verify_physical_casimir_moments.py
```

See the separate [scope review](scope_review.md). Original negative endpoint and cap tuning remain open. No ledger or criterion change.
