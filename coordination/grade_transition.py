"""Independent, incremental grade-only coordination recount.

No call to the milestone replay or scorer is made.  The transition is checked
against the immutable predecessor on the exact source main, using the same
declared atomic weights and all route/source states.  Archived historical
programs are replayed separately rather than asking the live 1.13 validator to
read a 1.14 ledger.
"""
from __future__ import annotations

import copy
import hashlib
import json
import re
import runpy
from fractions import Fraction as F
from pathlib import Path

REASON = ("Cross-family reviewed non-default partial grades on existing route(s); "
          "no criterion, status, weight, or completed-weight change.")
COMPLETION_REASON = ("Cross-family reviewed completion of existing adjoint overlap F02; "
                     "no criterion, weight, route, or scoring-rule change.")
COMPLETION_121_REASON = ("Cross-family reviewed completion of existing adjoint overlap F04 and F08; "
                         "no criterion, weight, route, or scoring-rule change.")
COMPLETION_122_REASON = ("Cross-family reviewed completion of existing adjoint overlap F03 and F07; "
                         "no criterion, weight, route, or scoring-rule change.")
COMPLETION_129_REASON = ("Cross-family reviewed completion of existing adjoint overlap F09; "
                         "no criterion, weight, route, or scoring-rule change.")
F09_129_HELD = ["D06.2","D09","D11","E07.2","E11","E12.2","E13.2","E14.2","E15.2","E16.2","F01","F05","F06"]
# Exact #980 scientific authorization: exact four signed independent scope records.
AUTH_130 = {'D03.2.2': {'proofs': {'9327f144481ac45a29055df2d0aa0bca40092993:n1/research/overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md': ('405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2',
                                                                                                                                                   952,
                                                                                                                                                   'Theorems '
                                                                                                                                                   '1,3,4,5: '
                                                                                                                                                   'short-distance '
                                                                                                                                                   'invertible '
                                                                                                                                                   'coordinates, '
                                                                                                                                                   'reflected '
                                                                                                                                                   'Gram '
                                                                                                                                                   'and '
                                                                                                                                                   'conserved '
                                                                                                                                                   'current '
                                                                                                                                                   'line '
                                                                                                                                                   'uniqueness.'),
                        'c36e0b4c5cb1fb13f1e180425c78e3ab6bfc5bc6:n1/research/overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md': ('674823e519b703f01a1f50f78ac91f3258a65b38',
                                                                                                                                                    951,
                                                                                                                                                    'Theorem '
                                                                                                                                                    '1, '
                                                                                                                                                    '(15), '
                                                                                                                                                    'Corollary '
                                                                                                                                                    '1 '
                                                                                                                                                    'and '
                                                                                                                                                    '(15b): '
                                                                                                                                                    'exact '
                                                                                                                                                    'physical '
                                                                                                                                                    'null '
                                                                                                                                                    'quotient, '
                                                                                                                                                    'derivative/profile '
                                                                                                                                                    'identities '
                                                                                                                                                    'and '
                                                                                                                                                    'admitted '
                                                                                                                                                    'retained-level '
                                                                                                                                                    'labels.'),
                        'f23a36a2d1f6bc8ac34d4471d4d6321bbd58ad79:n1/research/overlap_adjoint_20261205/overlap_schedule_older_fields_dec26.md': ('9619a59c52f07cfea9d24405b46bfa1a675e0575',
                                                                                                                                                 955,
                                                                                                                                                 'Theorem '
                                                                                                                                                 '2(a,b,c), '
                                                                                                                                                 '(9)–(12): '
                                                                                                                                                 'same-trajectory '
                                                                                                                                                 'lower '
                                                                                                                                                 'physical '
                                                                                                                                                 'comparison, '
                                                                                                                                                 'bounded '
                                                                                                                                                 'coordinates, '
                                                                                                                                                 'onto '
                                                                                                                                                 'quotient '
                                                                                                                                                 'and '
                                                                                                                                                 'exact '
                                                                                                                                                 'separated '
                                                                                                                                                 'correspondence.')},
             'review': ('8b05560ed08307fdd531da433bc59206967755ea:n1/research/overlap_adjoint_20261205/map130-frozen-review-D03-2-2-dec27.md',
                        'ec76de7dba97662265106eca141da2f7c50c554d',
                        980,
                        6517896318,
                        'OpenAI Dot GPT-6 /root/944_ward_math',
                        'OpenAI GPT-6',
                        'Anthropic Claude',
                        '§5, all five unchanged D03.2.2 clauses; §1 actual proof/author pins; signed different-family '
                        'scientific reviewer, exact root-recorder receipt.')},
 'D09': {'proofs': {'3d54b9c5889a93bda2add0e76c5637d2919ecc03:n1/research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md': ('5fdc4007b02847b5bae766d53876d553a19fee4e',
                                                                                                                                          971,
                                                                                                                                          'Theorems '
                                                                                                                                          '1–3, '
                                                                                                                                          'equations '
                                                                                                                                          '(1)–(7), '
                                                                                                                                          'Theorem '
                                                                                                                                          '4, '
                                                                                                                                          '§8 '
                                                                                                                                          'electric '
                                                                                                                                          'limitation: '
                                                                                                                                          'all-weight '
                                                                                                                                          'operator '
                                                                                                                                          'realization, '
                                                                                                                                          'dense '
                                                                                                                                          'energy '
                                                                                                                                          'graph '
                                                                                                                                          'domain '
                                                                                                                                          'and '
                                                                                                                                          'graded '
                                                                                                                                          'spacelike '
                                                                                                                                          'locality.')},
         'review': ('8b05560ed08307fdd531da433bc59206967755ea:n1/research/overlap_adjoint_20261205/map130-frozen-review-D09-dec27.md',
                    'a22c0cf2a16629c381af5bcb5ee32cd174ac7859',
                    980,
                    6517896399,
                    'OpenAI Dot GPT-6 /root/944_ward_math',
                    'OpenAI GPT-6',
                    'Anthropic Claude',
                    '§2, unchanged D09 clauses 1–3; §1 exact repaired #971 author proof; signed different-family '
                    'scientific reviewer, exact root-recorder receipt.')},
 'F01': {'proofs': {'3d54b9c5889a93bda2add0e76c5637d2919ecc03:n1/research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md': ('5fdc4007b02847b5bae766d53876d553a19fee4e',
                                                                                                                                          971,
                                                                                                                                          'Theorem '
                                                                                                                                          '2 '
                                                                                                                                          '(5), '
                                                                                                                                          'Theorem '
                                                                                                                                          '3(c), '
                                                                                                                                          'Theorem '
                                                                                                                                          '4(b,c) '
                                                                                                                                          '(9)–(10): '
                                                                                                                                          'all-weight '
                                                                                                                                          'common '
                                                                                                                                          'physical '
                                                                                                                                          'current '
                                                                                                                                          'distributions, '
                                                                                                                                          'full '
                                                                                                                                          'spinor '
                                                                                                                                          'localized '
                                                                                                                                          'operators '
                                                                                                                                          'and '
                                                                                                                                          'energy '
                                                                                                                                          'graph '
                                                                                                                                          'estimates.')},
         'review': ('8b05560ed08307fdd531da433bc59206967755ea:n1/research/overlap_adjoint_20261205/map130-frozen-review-F01-dec27.md',
                    '74145f31a10c9641ffb3ca5d4bb48083f9a9066e',
                    980,
                    6517896530,
                    'OpenAI Dot GPT-6 /root/944_ward_math',
                    'OpenAI GPT-6',
                    'Anthropic Claude',
                    '§3, unchanged F01 clauses 1–2; §1 exact repaired #971 author and inherited current pins; signed '
                    'different-family scientific reviewer, exact root-recorder receipt.')},
 'F05': {'proofs': {'3d54b9c5889a93bda2add0e76c5637d2919ecc03:n1/research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md': ('5fdc4007b02847b5bae766d53876d553a19fee4e',
                                                                                                                                          971,
                                                                                                                                          'Theorems '
                                                                                                                                          '2,3(c),4(a,b,c) '
                                                                                                                                          '(5),(8)–(10), '
                                                                                                                                          'Corollary '
                                                                                                                                          '1 '
                                                                                                                                          '(28): '
                                                                                                                                          'full '
                                                                                                                                          'local '
                                                                                                                                          'invariant '
                                                                                                                                          'domain '
                                                                                                                                          'and '
                                                                                                                                          'exact '
                                                                                                                                          'interleaved '
                                                                                                                                          'charge-product '
                                                                                                                                          'graph-limit '
                                                                                                                                          'exchange.')},
         'review': ('8b05560ed08307fdd531da433bc59206967755ea:n1/research/overlap_adjoint_20261205/map130-frozen-review-F05-dec27.md',
                    'a48d89d360433cc401e2b4d1c2672db531005386',
                    980,
                    6517896621,
                    'OpenAI Dot GPT-6 /root/944_ward_math',
                    'OpenAI GPT-6',
                    'Anthropic Claude',
                    '§4, unchanged F05 clauses 1–3; §1 exact repaired #971 author proof and inherited graph/product '
                    'limits; signed different-family scientific reviewer, exact root-recorder receipt.')}}
WEIGHTS_130 = {"D03.2.2": F(6,5), "D09": F(2), "F01": F(1), "F05": F(2)}
HELD_130 = ["D01.2", "D06.2", "D08", "D11", "D12", "E07.2", "E08.2", "E09", "E10.2", "E11",
            "E12.2", "E13.2", "E14.2", "E15.2", "E16.2", "F06"]
AUTH_135 = {'rows': [{'atom': 'E07.2',
           'route': 'adjoint_overlap',
           'weight': '9/5',
           'prior_grade': '1/2',
           'grade': '3/4',
           'status': 'partial',
           'grade_basis': 'Two nested surface fluxes calibrate physical current modulus; original six '
                          'breaking rows on fixed positive nested cells, growing Borel windows and rough '
                          'flags, shrinking grids and fixed-anchor rounded rays. Complete physical local '
                          'counted family and independent six-plane transported clovers, continuum '
                          'curvature-action force and concentrated direct triple shifts; outward interval '
                          'numerical contacts vanish after the signed completion. Full E07.2 is explicitly '
                          'HOLD: separate raw/unsubtracted and arbitrary unintegrated history rows require '
                          'Z_N/beta_N(U_*), individual raw coefficient replacement before absolute sum, '
                          'simultaneous raw multiple breaking and Dirac low-window spectral matching remain '
                          'open.',
           'review': 'overlap_local_ward_coefficients_review_dec28.md',
           'reviewer': 'Google Antigravity Gemini (Google DeepMind)',
           'reviewer_family': 'Google Gemini',
           'author_family': 'OpenAI GPT-6',
           'review_sections': 'Signed independent third-model-family AI issue comment 8140527944 on PR '
                              '#1113, exact inspected head/tree; original scope note provides contextual '
                              'proof review and is not attributed to Gemini. All original acceptance '
                              'clauses, explicit limits and exclusions in the archived signed comment. Not a '
                              'human review.',
           'review_receipt': {'kind': 'signed_issue_comment',
                              'id': 8140527944,
                              'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                              'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1113#issuecomment-8140527944',
                              'author_id': 256404220,
                              'author_login': 'lbotao399-stack',
                              'inspected_commit': '43e97f0aaa1b90c33cac9c1a647360c44b83ffc7',
                              'inspected_tree': '4d69cda57becc09204ca0d972d5001b72d24b63f',
                              'comment_record_path': 'n1/milestones/grade_transitions/map_1_35_0_scientific_comment_1113.json',
                              'comment_record_blob': '84a17db3b08e68e7691374f2965c6af35eb97aee',
                              'body_sha256': 'b46cb8c819e85b8f0e16c2dffafc33c882e232b76fb109b62aed4e2f7fbb759e',
                              'created_at': '2026-12-28T05:40:38Z',
                              'updated_at': '2026-12-28T05:40:38Z'},
           'proofs': ['overlap_local_ward_coefficients_dec28.md',
                      'overlap_local_ward_force_dec28.md',
                      'overlap_local_ward_incidence_dec28.md',
                      'overlap_local_ward_limits_dec28.md',
                      'overlap_local_ward_count_dec28.md',
                      'overlap_local_ward_curvature_pairs_dec28.md',
                      'overlap_local_ward_curvature_paths_dec28.md',
                      'overlap_local_ward_distance_dec28.md',
                      'overlap_local_ward_readings_dec28.md',
                      'overlap_local_ward_separated_dec28.md',
                      'check_overlap_local_ward_dec28.py',
                      'check_overlap_local_ward_force_dec28.py',
                      'overlap_absolute_modulus_dec27.md',
                      'overlap_absolute_ward_dec27.md',
                      'overlap_absolute_incidence_dec27.md',
                      'overlap_absolute_enclosure_dec27.md',
                      'overlap_absolute_affine_dec27.md',
                      'overlap_absolute_vectors_dec27.md',
                      'check_overlap_absolute_dec27.py',
                      'overlap_reconstruction_release_dec27.md',
                      'overlap_reconstruction_averages_dec27.md',
                      'overlap_reconstruction_flags_dec27.md',
                      'overlap_reconstruction_gauge_dec27.md',
                      'overlap_reconstruction_tied_dec27.md',
                      'overlap_reconstruction_windows_dec27.md',
                      'check_overlap_reconstruction_dec27.py',
                      'overlap_measured_limits_dec28.md',
                      'overlap_measured_nested_dec27.md',
                      'overlap_measured_rays_dec27.md',
                      'overlap_measured_contacts_dec27.md',
                      'check_overlap_measured_paths_dec28.py',
                      'overlap_ward_contact_measure_dec28.md',
                      'overlap_ward_contact_triple_dec28.md',
                      'overlap_ward_physical_tests_dec28.md',
                      'overlap_ward_cubic_integral_dec28.md',
                      'overlap_ward_mass_response_dec28.md',
                      'overlap_ward_mass_retained_dec28.md',
                      'overlap_ward_mass_symbol_dec28.md',
                      'overlap_ward_mass_transfer_dec28.md',
                      'check_overlap_ward_cubic_proof_dec28.py',
                      'check_overlap_ward_mass_integral_dec28.py',
                      'check_overlap_ward_mass_symbol_dec28.py',
                      'check_overlap_ward_physical_tests_dec28.py'],
           'proof_sections': {'overlap_local_ward_coefficients_dec28.md': 'Original proof contribution to '
                                                                          'the signed clause-by-clause '
                                                                          'scope; precise equations and '
                                                                          'limits enumerated in cited signed '
                                                                          'comment.',
                              'overlap_local_ward_force_dec28.md': 'Original proof contribution to the '
                                                                   'signed clause-by-clause scope; precise '
                                                                   'equations and limits enumerated in cited '
                                                                   'signed comment.',
                              'overlap_local_ward_incidence_dec28.md': 'Original proof contribution to the '
                                                                       'signed clause-by-clause scope; '
                                                                       'precise equations and limits '
                                                                       'enumerated in cited signed comment.',
                              'overlap_local_ward_limits_dec28.md': 'Original proof contribution to the '
                                                                    'signed clause-by-clause scope; precise '
                                                                    'equations and limits enumerated in '
                                                                    'cited signed comment.',
                              'overlap_local_ward_count_dec28.md': 'Original proof contribution to the '
                                                                   'signed clause-by-clause scope; precise '
                                                                   'equations and limits enumerated in cited '
                                                                   'signed comment.',
                              'overlap_local_ward_curvature_pairs_dec28.md': 'Original proof contribution to '
                                                                             'the signed clause-by-clause '
                                                                             'scope; precise equations and '
                                                                             'limits enumerated in cited '
                                                                             'signed comment.',
                              'overlap_local_ward_curvature_paths_dec28.md': 'Original proof contribution to '
                                                                             'the signed clause-by-clause '
                                                                             'scope; precise equations and '
                                                                             'limits enumerated in cited '
                                                                             'signed comment.',
                              'overlap_local_ward_distance_dec28.md': 'Original proof contribution to the '
                                                                      'signed clause-by-clause scope; '
                                                                      'precise equations and limits '
                                                                      'enumerated in cited signed comment.',
                              'overlap_local_ward_readings_dec28.md': 'Original proof contribution to the '
                                                                      'signed clause-by-clause scope; '
                                                                      'precise equations and limits '
                                                                      'enumerated in cited signed comment.',
                              'overlap_local_ward_separated_dec28.md': 'Original proof contribution to the '
                                                                       'signed clause-by-clause scope; '
                                                                       'precise equations and limits '
                                                                       'enumerated in cited signed comment.',
                              'check_overlap_local_ward_dec28.py': 'Exact finite fixture checker only; not '
                                                                   'analytic uniformity proof.',
                              'check_overlap_local_ward_force_dec28.py': 'Exact finite fixture checker only; '
                                                                         'not analytic uniformity proof.',
                              'overlap_absolute_modulus_dec27.md': 'Original proof contribution to the '
                                                                   'signed clause-by-clause scope; precise '
                                                                   'equations and limits enumerated in cited '
                                                                   'signed comment.',
                              'overlap_absolute_ward_dec27.md': 'Original proof contribution to the signed '
                                                                'clause-by-clause scope; precise equations '
                                                                'and limits enumerated in cited signed '
                                                                'comment.',
                              'overlap_absolute_incidence_dec27.md': 'Original proof contribution to the '
                                                                     'signed clause-by-clause scope; precise '
                                                                     'equations and limits enumerated in '
                                                                     'cited signed comment.',
                              'overlap_absolute_enclosure_dec27.md': 'Original proof contribution to the '
                                                                     'signed clause-by-clause scope; precise '
                                                                     'equations and limits enumerated in '
                                                                     'cited signed comment.',
                              'overlap_absolute_affine_dec27.md': 'Original proof contribution to the signed '
                                                                  'clause-by-clause scope; precise equations '
                                                                  'and limits enumerated in cited signed '
                                                                  'comment.',
                              'overlap_absolute_vectors_dec27.md': 'Original proof contribution to the '
                                                                   'signed clause-by-clause scope; precise '
                                                                   'equations and limits enumerated in cited '
                                                                   'signed comment.',
                              'check_overlap_absolute_dec27.py': 'Exact finite fixture checker only; not '
                                                                 'analytic uniformity proof.',
                              'overlap_reconstruction_release_dec27.md': 'Original proof contribution to the '
                                                                         'signed clause-by-clause scope; '
                                                                         'precise equations and limits '
                                                                         'enumerated in cited signed '
                                                                         'comment.',
                              'overlap_reconstruction_averages_dec27.md': 'Original proof contribution to '
                                                                          'the signed clause-by-clause '
                                                                          'scope; precise equations and '
                                                                          'limits enumerated in cited signed '
                                                                          'comment.',
                              'overlap_reconstruction_flags_dec27.md': 'Original proof contribution to the '
                                                                       'signed clause-by-clause scope; '
                                                                       'precise equations and limits '
                                                                       'enumerated in cited signed comment.',
                              'overlap_reconstruction_gauge_dec27.md': 'Original proof contribution to the '
                                                                       'signed clause-by-clause scope; '
                                                                       'precise equations and limits '
                                                                       'enumerated in cited signed comment.',
                              'overlap_reconstruction_tied_dec27.md': 'Original proof contribution to the '
                                                                      'signed clause-by-clause scope; '
                                                                      'precise equations and limits '
                                                                      'enumerated in cited signed comment.',
                              'overlap_reconstruction_windows_dec27.md': 'Original proof contribution to the '
                                                                         'signed clause-by-clause scope; '
                                                                         'precise equations and limits '
                                                                         'enumerated in cited signed '
                                                                         'comment.',
                              'check_overlap_reconstruction_dec27.py': 'Exact finite fixture checker only; '
                                                                       'not analytic uniformity proof.',
                              'overlap_measured_limits_dec28.md': 'Original proof contribution to the signed '
                                                                  'clause-by-clause scope; precise equations '
                                                                  'and limits enumerated in cited signed '
                                                                  'comment.',
                              'overlap_measured_nested_dec27.md': 'Original proof contribution to the signed '
                                                                  'clause-by-clause scope; precise equations '
                                                                  'and limits enumerated in cited signed '
                                                                  'comment.',
                              'overlap_measured_rays_dec27.md': 'Original proof contribution to the signed '
                                                                'clause-by-clause scope; precise equations '
                                                                'and limits enumerated in cited signed '
                                                                'comment.',
                              'overlap_measured_contacts_dec27.md': 'Original proof contribution to the '
                                                                    'signed clause-by-clause scope; precise '
                                                                    'equations and limits enumerated in '
                                                                    'cited signed comment.',
                              'check_overlap_measured_paths_dec28.py': 'Exact finite fixture checker only; '
                                                                       'not analytic uniformity proof.',
                              'overlap_ward_contact_measure_dec28.md': 'Original proof contribution to the '
                                                                       'signed clause-by-clause scope; '
                                                                       'precise equations and limits '
                                                                       'enumerated in cited signed comment.',
                              'overlap_ward_contact_triple_dec28.md': 'Original proof contribution to the '
                                                                      'signed clause-by-clause scope; '
                                                                      'precise equations and limits '
                                                                      'enumerated in cited signed comment.',
                              'overlap_ward_physical_tests_dec28.md': 'Original proof contribution to the '
                                                                      'signed clause-by-clause scope; '
                                                                      'precise equations and limits '
                                                                      'enumerated in cited signed comment.',
                              'overlap_ward_cubic_integral_dec28.md': 'Original proof contribution to the '
                                                                      'signed clause-by-clause scope; '
                                                                      'precise equations and limits '
                                                                      'enumerated in cited signed comment.',
                              'overlap_ward_mass_response_dec28.md': 'Original proof contribution to the '
                                                                     'signed clause-by-clause scope; precise '
                                                                     'equations and limits enumerated in '
                                                                     'cited signed comment.',
                              'overlap_ward_mass_retained_dec28.md': 'Original proof contribution to the '
                                                                     'signed clause-by-clause scope; precise '
                                                                     'equations and limits enumerated in '
                                                                     'cited signed comment.',
                              'overlap_ward_mass_symbol_dec28.md': 'Original proof contribution to the '
                                                                   'signed clause-by-clause scope; precise '
                                                                   'equations and limits enumerated in cited '
                                                                   'signed comment.',
                              'overlap_ward_mass_transfer_dec28.md': 'Original proof contribution to the '
                                                                     'signed clause-by-clause scope; precise '
                                                                     'equations and limits enumerated in '
                                                                     'cited signed comment.',
                              'check_overlap_ward_cubic_proof_dec28.py': 'Exact finite fixture checker only; '
                                                                         'not analytic uniformity proof.',
                              'check_overlap_ward_mass_integral_dec28.py': 'Exact finite fixture checker '
                                                                           'only; not analytic uniformity '
                                                                           'proof.',
                              'check_overlap_ward_mass_symbol_dec28.py': 'Exact finite fixture checker only; '
                                                                         'not analytic uniformity proof.',
                              'check_overlap_ward_physical_tests_dec28.py': 'Exact finite fixture checker '
                                                                            'only; not analytic uniformity '
                                                                            'proof.'}},
          {'atom': 'E15.2',
           'route': 'adjoint_overlap',
           'weight': '4/5',
           'prior_grade': '3/4',
           'grade': '1',
           'status': 'complete',
           'grade_basis': 'All four original frozen clauses on the same selected normalized physical source '
                          'domain: local momentum Taylor subtraction and invertible independent '
                          'null/equation-column triangular transformation restore all omitted Taylor-band '
                          'contacts and leave pure source derivations with full graded quantum consistency. '
                          'Uniform → Connected → Lift is acyclic; continuum sector logarithms only where '
                          'Z(0)=1; the original fluctuating undivided density, gauge and Z4/index phases '
                          'retain all saturation strata.',
           'review': 'overlap_gap_ward_lift_review_dec27.md',
           'reviewer': 'Google Antigravity Gemini (Google DeepMind)',
           'reviewer_family': 'Google Gemini',
           'author_family': 'OpenAI GPT-6',
           'review_sections': 'Signed independent third-model-family AI issue comment 8140527248 on PR '
                              '#1081, exact inspected head/tree; original scope note provides contextual '
                              'proof review and is not attributed to Gemini. All original acceptance '
                              'clauses, explicit limits and exclusions in the archived signed comment. Not a '
                              'human review.',
           'review_receipt': {'kind': 'signed_issue_comment',
                              'id': 8140527248,
                              'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                              'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1081#issuecomment-8140527248',
                              'author_id': 256404220,
                              'author_login': 'lbotao399-stack',
                              'inspected_commit': '13a0dc88d5955437f14494d9f05a3499d21fdc1b',
                              'inspected_tree': 'dc9a7bdf8c7a3f7cf4b6b6e273c98f7ee34c0061',
                              'comment_record_path': 'n1/milestones/grade_transitions/map_1_35_0_scientific_comment_1081.json',
                              'comment_record_blob': '9366b02a448915471189551b8c0a9fda7b2ae8ab',
                              'body_sha256': 'b1bc95b81217335e8e66c5fed3d83e122231f488c9b2172f7a768f359ae94037',
                              'created_at': '2026-12-28T05:40:36Z',
                              'updated_at': '2026-12-28T05:40:36Z'},
           'proofs': ['overlap_gap_ward_null_dec27.md',
                      'overlap_gap_ward_lift_dec27.md',
                      'overlap_gap_ward_connected_dec27.md',
                      'overlap_gap_ward_subtraction_dec27.md',
                      'overlap_gap_ward_uniform_dec27.md',
                      'overlap_gap_ward_measured_dec27.md',
                      'overlap_gap_ward_ordered_dec27.md',
                      'check_overlap_gap_ward_dec27.py',
                      'overlap_joint_currents_ordered_dec28.md',
                      'overlap_joint_currents_curvature_dec28.md'],
           'proof_sections': {'overlap_gap_ward_null_dec27.md': 'Original proof contribution to the signed '
                                                                'clause-by-clause scope; precise equations '
                                                                'and limits enumerated in cited signed '
                                                                'comment.',
                              'overlap_gap_ward_lift_dec27.md': 'Original proof contribution to the signed '
                                                                'clause-by-clause scope; precise equations '
                                                                'and limits enumerated in cited signed '
                                                                'comment.',
                              'overlap_gap_ward_connected_dec27.md': 'Original proof contribution to the '
                                                                     'signed clause-by-clause scope; precise '
                                                                     'equations and limits enumerated in '
                                                                     'cited signed comment.',
                              'overlap_gap_ward_subtraction_dec27.md': 'Original proof contribution to the '
                                                                       'signed clause-by-clause scope; '
                                                                       'precise equations and limits '
                                                                       'enumerated in cited signed comment.',
                              'overlap_gap_ward_uniform_dec27.md': 'Original proof contribution to the '
                                                                   'signed clause-by-clause scope; precise '
                                                                   'equations and limits enumerated in cited '
                                                                   'signed comment.',
                              'overlap_gap_ward_measured_dec27.md': 'Original proof contribution to the '
                                                                    'signed clause-by-clause scope; precise '
                                                                    'equations and limits enumerated in '
                                                                    'cited signed comment.',
                              'overlap_gap_ward_ordered_dec27.md': 'Original proof contribution to the '
                                                                   'signed clause-by-clause scope; precise '
                                                                   'equations and limits enumerated in cited '
                                                                   'signed comment.',
                              'check_overlap_gap_ward_dec27.py': 'Exact finite fixture checker only; not '
                                                                 'analytic uniformity proof.',
                              'overlap_joint_currents_ordered_dec28.md': 'Original proof contribution to the '
                                                                         'signed clause-by-clause scope; '
                                                                         'precise equations and limits '
                                                                         'enumerated in cited signed '
                                                                         'comment.',
                              'overlap_joint_currents_curvature_dec28.md': 'Original proof contribution to '
                                                                           'the signed clause-by-clause '
                                                                           'scope; precise equations and '
                                                                           'limits enumerated in cited '
                                                                           'signed comment.'},
           'hypothesis_checks': ['Original November and A/B/C/D/F baseline, common massless four-axis AP '
                                 'periodic-gauge trivial-center selected physical e=0 trajectory.',
                                 'Null/Lift/Subtraction: independent source directions, exact local '
                                 'counterterms and restored Taylor contacts at each finite weight, all '
                                 'singletons fixed.',
                                 'Uniform and Connected: actual common supported physical sector threshold '
                                 'and normalized local logarithm, not log of microscopic vacuum density.',
                                 'Measured/Ordered and #1148: complete original measured-plus-polynomial '
                                 'source, graded brackets and gauge/sector constraints before higher '
                                 'mixing.'],
           'excluded_claims': ['No additional E07.2/E08.2/E10.2/E12.2/D01.2, Wilson, H1 or U1 credit; E07.2 '
                               'full completion explicitly held.',
                               'No independent unsubtracted raw-channel limits or unconditional '
                               'lattice-to-mass-gap claim. Finite checkers certify only finite identities; '
                               'third-family AI review, not human peer review.'],
           'next_action': 'Continue independently held raw normalized and low-window obligations without '
                          'weakening any original criterion.'},
          {'atom': 'E16.2',
           'route': 'adjoint_overlap',
           'weight': '4/5',
           'prior_grade': '3/4',
           'grade': '1',
           'status': 'complete',
           'grade_basis': 'All four original frozen clauses: one complete common hierarchy for arbitrary '
                          'fixed finite polynomial weights and stress/current multiplicity, the full '
                          'Schedule elementary measured list and independent standalone six-run Y. Exact '
                          'inside-measure mixed Eq/current/Y Lambda_N contact, restriction-compatible '
                          'exp(-Lambda_N) and inverse, untouched singletons fixed, ordered undivided '
                          'original Ward, boundary/domain motion, weak Borel whole coefficients and '
                          'gauge/Z4/index phase before higher mixing establish all four real variations '
                          'without spectator-dependent fitting or discarded sectors.',
           'review': 'overlap_joint_currents_ordered_review_dec28.md',
           'reviewer': 'Google Antigravity Gemini (Google DeepMind)',
           'reviewer_family': 'Google Gemini',
           'author_family': 'OpenAI GPT-6',
           'review_sections': 'Signed independent third-model-family AI issue comment 8140526625 on PR '
                              '#1148, exact inspected head/tree; original scope note provides contextual '
                              'proof review and is not attributed to Gemini. All original acceptance '
                              'clauses, explicit limits and exclusions in the archived signed comment. Not a '
                              'human review.',
           'review_receipt': {'kind': 'signed_issue_comment',
                              'id': 8140526625,
                              'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                              'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1148#issuecomment-8140526625',
                              'author_id': 256404220,
                              'author_login': 'lbotao399-stack',
                              'inspected_commit': 'ff24a81b9b0badf0837af3a5994da5022f9de3c3',
                              'inspected_tree': '0012e66c75e7e659c08a995bbb69947fb844cb80',
                              'comment_record_path': 'n1/milestones/grade_transitions/map_1_35_0_scientific_comment_1148.json',
                              'comment_record_blob': '4de95c6364b085bc4bb823018c3deb613ee83cc8',
                              'body_sha256': '70544e446fa1e6d319664475ba9d926697af449564026011477cf4587f71b457',
                              'created_at': '2026-12-28T05:40:34Z',
                              'updated_at': '2026-12-28T05:40:34Z'},
           'proofs': ['overlap_joint_currents_ordered_dec28.md',
                      'overlap_joint_currents_curvature_dec28.md',
                      'overlap_joint_currents_sites_dec28.md',
                      'overlap_joint_currents_averages_dec28.md',
                      'overlap_joint_currents_probes_dec28.md',
                      'check_overlap_joint_currents_dec28.py',
                      'overlap_gap_ward_lift_dec27.md',
                      'overlap_gap_ward_measured_dec27.md',
                      'overlap_gap_ward_ordered_dec27.md',
                      'overlap_gap_ward_connected_dec27.md',
                      'overlap_gap_ward_uniform_dec27.md',
                      'overlap_local_ward_curvature_pairs_dec28.md',
                      'overlap_local_ward_incidence_dec28.md'],
           'proof_sections': {'overlap_joint_currents_ordered_dec28.md': 'Original proof contribution to the '
                                                                         'signed clause-by-clause scope; '
                                                                         'precise equations and limits '
                                                                         'enumerated in cited signed '
                                                                         'comment.',
                              'overlap_joint_currents_curvature_dec28.md': 'Original proof contribution to '
                                                                           'the signed clause-by-clause '
                                                                           'scope; precise equations and '
                                                                           'limits enumerated in cited '
                                                                           'signed comment.',
                              'overlap_joint_currents_sites_dec28.md': 'Original proof contribution to the '
                                                                       'signed clause-by-clause scope; '
                                                                       'precise equations and limits '
                                                                       'enumerated in cited signed comment.',
                              'overlap_joint_currents_averages_dec28.md': 'Original proof contribution to '
                                                                          'the signed clause-by-clause '
                                                                          'scope; precise equations and '
                                                                          'limits enumerated in cited signed '
                                                                          'comment.',
                              'overlap_joint_currents_probes_dec28.md': 'Original proof contribution to the '
                                                                        'signed clause-by-clause scope; '
                                                                        'precise equations and limits '
                                                                        'enumerated in cited signed comment.',
                              'check_overlap_joint_currents_dec28.py': 'Exact finite fixture checker only; '
                                                                       'not analytic uniformity proof.',
                              'overlap_gap_ward_lift_dec27.md': 'Original proof contribution to the signed '
                                                                'clause-by-clause scope; precise equations '
                                                                'and limits enumerated in cited signed '
                                                                'comment.',
                              'overlap_gap_ward_measured_dec27.md': 'Original proof contribution to the '
                                                                    'signed clause-by-clause scope; precise '
                                                                    'equations and limits enumerated in '
                                                                    'cited signed comment.',
                              'overlap_gap_ward_ordered_dec27.md': 'Original proof contribution to the '
                                                                   'signed clause-by-clause scope; precise '
                                                                   'equations and limits enumerated in cited '
                                                                   'signed comment.',
                              'overlap_gap_ward_connected_dec27.md': 'Original proof contribution to the '
                                                                     'signed clause-by-clause scope; precise '
                                                                     'equations and limits enumerated in '
                                                                     'cited signed comment.',
                              'overlap_gap_ward_uniform_dec27.md': 'Original proof contribution to the '
                                                                   'signed clause-by-clause scope; precise '
                                                                   'equations and limits enumerated in cited '
                                                                   'signed comment.',
                              'overlap_local_ward_curvature_pairs_dec28.md': 'Original proof contribution to '
                                                                             'the signed clause-by-clause '
                                                                             'scope; precise equations and '
                                                                             'limits enumerated in cited '
                                                                             'signed comment.',
                              'overlap_local_ward_incidence_dec28.md': 'Original proof contribution to the '
                                                                       'signed clause-by-clause scope; '
                                                                       'precise equations and limits '
                                                                       'enumerated in cited signed comment.'},
           'hypothesis_checks': ['Original November and A/B/C/D/F baseline, common massless four-axis AP '
                                 'periodic-gauge trivial-center selected physical e=0 trajectory.',
                                 'Ordered/Sites/Averages/Probes: common actual measured-plus-polynomial '
                                 'hierarchy with all fixed finite current and stress multiplicities; '
                                 'integrated TV and slow exhaustion.',
                                 'Curvature: exact independent standalone six-run Y mixed equation-current '
                                 'contact, exp(-Lambda_N), restriction to all sublists and no additional '
                                 'singleton correction.',
                                 'Undivided original ordered transposes and complete chiral/index '
                                 'projection; all four real supersymmetries on same four-axis AP physical '
                                 'measure.'],
           'excluded_claims': ['No additional E07.2/E08.2/E10.2/E12.2/D01.2, Wilson, H1 or U1 credit; E07.2 '
                               'full completion explicitly held.',
                               'No independent unsubtracted raw-channel limits or unconditional '
                               'lattice-to-mass-gap claim. Finite checkers certify only finite identities; '
                               'third-family AI review, not human peer review.'],
           'next_action': 'Continue independently held raw normalized and low-window obligations without '
                          'weakening any original criterion.'}],
 'sources': {'overlap_gap_ward_lift_review_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_gap_ward_lift_review_dec27.md',
                                                       'path': 'n1/research/overlap_adjoint_20261205/overlap_gap_ward_lift_review_dec27.md',
                                                       'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                       'blob_sha': '293558a3b79de5f770855f8a7122dd942a0cce04',
                                                       'kind': 'scope_review',
                                                       'pull_request': 1081,
                                                       'availability': 'assessed_main',
                                                       'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_gap_ward_lift_review_dec27.md'},
             'overlap_gap_ward_null_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_gap_ward_null_dec27.md',
                                                'path': 'n1/research/overlap_adjoint_20261205/overlap_gap_ward_null_dec27.md',
                                                'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                'blob_sha': 'f02861e403875725d3b58c508a34430e15121453',
                                                'kind': 'proof_note',
                                                'pull_request': 1081,
                                                'availability': 'assessed_main',
                                                'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_gap_ward_null_dec27.md'},
             'overlap_gap_ward_lift_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_gap_ward_lift_dec27.md',
                                                'path': 'n1/research/overlap_adjoint_20261205/overlap_gap_ward_lift_dec27.md',
                                                'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                'blob_sha': '2bfc7e92992d2c84b69b37cf0fcae96265a36942',
                                                'kind': 'proof_note',
                                                'pull_request': 1081,
                                                'availability': 'assessed_main',
                                                'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_gap_ward_lift_dec27.md'},
             'overlap_gap_ward_connected_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_gap_ward_connected_dec27.md',
                                                     'path': 'n1/research/overlap_adjoint_20261205/overlap_gap_ward_connected_dec27.md',
                                                     'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                     'blob_sha': '33a85666600d0352851d8284d1390686ac34eefa',
                                                     'kind': 'proof_note',
                                                     'pull_request': 1081,
                                                     'availability': 'assessed_main',
                                                     'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_gap_ward_connected_dec27.md'},
             'overlap_gap_ward_subtraction_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_gap_ward_subtraction_dec27.md',
                                                       'path': 'n1/research/overlap_adjoint_20261205/overlap_gap_ward_subtraction_dec27.md',
                                                       'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                       'blob_sha': '227151097cddfcf5ebc03654df07c4e3d850f2dc',
                                                       'kind': 'proof_note',
                                                       'pull_request': 1081,
                                                       'availability': 'assessed_main',
                                                       'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_gap_ward_subtraction_dec27.md'},
             'overlap_gap_ward_uniform_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_gap_ward_uniform_dec27.md',
                                                   'path': 'n1/research/overlap_adjoint_20261205/overlap_gap_ward_uniform_dec27.md',
                                                   'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                   'blob_sha': 'a2a80e3ffc7dbffc004a23dcb4d8cdf2b03a9052',
                                                   'kind': 'proof_note',
                                                   'pull_request': 1081,
                                                   'availability': 'assessed_main',
                                                   'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_gap_ward_uniform_dec27.md'},
             'overlap_gap_ward_measured_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_gap_ward_measured_dec27.md',
                                                    'path': 'n1/research/overlap_adjoint_20261205/overlap_gap_ward_measured_dec27.md',
                                                    'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                    'blob_sha': 'c764b5046916274e977075e67ae988b315510e36',
                                                    'kind': 'proof_note',
                                                    'pull_request': 1081,
                                                    'availability': 'assessed_main',
                                                    'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_gap_ward_measured_dec27.md'},
             'overlap_gap_ward_ordered_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_gap_ward_ordered_dec27.md',
                                                   'path': 'n1/research/overlap_adjoint_20261205/overlap_gap_ward_ordered_dec27.md',
                                                   'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                   'blob_sha': 'b2bf9f90cbcfe5e63dd023f240339b1b9c12dd95',
                                                   'kind': 'proof_note',
                                                   'pull_request': 1081,
                                                   'availability': 'assessed_main',
                                                   'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_gap_ward_ordered_dec27.md'},
             'check_overlap_gap_ward_dec27.py': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/check_overlap_gap_ward_dec27.py',
                                                 'path': 'n1/research/overlap_adjoint_20261205/check_overlap_gap_ward_dec27.py',
                                                 'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                 'blob_sha': '6908bc010fcb6b2062d6d0a7c48d0084543dce80',
                                                 'kind': 'proof_note',
                                                 'pull_request': 1081,
                                                 'availability': 'assessed_main',
                                                 'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/check_overlap_gap_ward_dec27.py'},
             'overlap_joint_currents_ordered_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_joint_currents_ordered_dec28.md',
                                                         'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_currents_ordered_dec28.md',
                                                         'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                         'blob_sha': 'a2106e98cc36c0c0179f8c95f14cdcdd39bf1bb8',
                                                         'kind': 'proof_note',
                                                         'pull_request': 1148,
                                                         'availability': 'assessed_main',
                                                         'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_joint_currents_ordered_dec28.md'},
             'overlap_joint_currents_curvature_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_joint_currents_curvature_dec28.md',
                                                           'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_currents_curvature_dec28.md',
                                                           'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                           'blob_sha': '4c3c8af31f9a9cb92cc69ed726e386abb620a015',
                                                           'kind': 'proof_note',
                                                           'pull_request': 1148,
                                                           'availability': 'assessed_main',
                                                           'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_joint_currents_curvature_dec28.md'},
             'overlap_joint_currents_ordered_review_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_joint_currents_ordered_review_dec28.md',
                                                                'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_currents_ordered_review_dec28.md',
                                                                'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                                'blob_sha': '6ca928ae7ffea878ebc8fc1a862a637222829409',
                                                                'kind': 'scope_review',
                                                                'pull_request': 1148,
                                                                'availability': 'assessed_main',
                                                                'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_joint_currents_ordered_review_dec28.md'},
             'overlap_joint_currents_sites_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_joint_currents_sites_dec28.md',
                                                       'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_currents_sites_dec28.md',
                                                       'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                       'blob_sha': '34ebae9a8c9042c1402926c2be9c16d449e5fcca',
                                                       'kind': 'proof_note',
                                                       'pull_request': 1148,
                                                       'availability': 'assessed_main',
                                                       'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_joint_currents_sites_dec28.md'},
             'overlap_joint_currents_averages_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_joint_currents_averages_dec28.md',
                                                          'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_currents_averages_dec28.md',
                                                          'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                          'blob_sha': '19418ac368518e453f997f8a0937614a54ba0354',
                                                          'kind': 'proof_note',
                                                          'pull_request': 1148,
                                                          'availability': 'assessed_main',
                                                          'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_joint_currents_averages_dec28.md'},
             'overlap_joint_currents_probes_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_joint_currents_probes_dec28.md',
                                                        'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_currents_probes_dec28.md',
                                                        'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                        'blob_sha': '489d482a536ee97083e6ef81aaf548cd6744b97e',
                                                        'kind': 'proof_note',
                                                        'pull_request': 1148,
                                                        'availability': 'assessed_main',
                                                        'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_joint_currents_probes_dec28.md'},
             'check_overlap_joint_currents_dec28.py': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/check_overlap_joint_currents_dec28.py',
                                                       'path': 'n1/research/overlap_adjoint_20261205/check_overlap_joint_currents_dec28.py',
                                                       'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                       'blob_sha': '2c7ed9935d37ad825d6a87dd92056f981cbab369',
                                                       'kind': 'proof_note',
                                                       'pull_request': 1148,
                                                       'availability': 'assessed_main',
                                                       'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/check_overlap_joint_currents_dec28.py'},
             'overlap_local_ward_curvature_pairs_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_local_ward_curvature_pairs_dec28.md',
                                                             'path': 'n1/research/overlap_adjoint_20261205/overlap_local_ward_curvature_pairs_dec28.md',
                                                             'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                             'blob_sha': 'd822a111342b8fb3abadd5dc4c1e28337bb57624',
                                                             'kind': 'proof_note',
                                                             'pull_request': 1113,
                                                             'availability': 'assessed_main',
                                                             'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_local_ward_curvature_pairs_dec28.md'},
             'overlap_local_ward_incidence_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_local_ward_incidence_dec28.md',
                                                       'path': 'n1/research/overlap_adjoint_20261205/overlap_local_ward_incidence_dec28.md',
                                                       'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                       'blob_sha': '39dcf4cad175eddb0bda9a7dcb317680d38b5183',
                                                       'kind': 'proof_note',
                                                       'pull_request': 1113,
                                                       'availability': 'assessed_main',
                                                       'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_local_ward_incidence_dec28.md'},
             'overlap_local_ward_coefficients_review_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_local_ward_coefficients_review_dec28.md',
                                                                 'path': 'n1/research/overlap_adjoint_20261205/overlap_local_ward_coefficients_review_dec28.md',
                                                                 'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                                 'blob_sha': 'a1c03d31fb655647923544fd8c20bd86cbf4f4a5',
                                                                 'kind': 'scope_review',
                                                                 'pull_request': 1113,
                                                                 'availability': 'assessed_main',
                                                                 'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_local_ward_coefficients_review_dec28.md'},
             'overlap_local_ward_coefficients_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_local_ward_coefficients_dec28.md',
                                                          'path': 'n1/research/overlap_adjoint_20261205/overlap_local_ward_coefficients_dec28.md',
                                                          'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                          'blob_sha': '5f5045f046215936ef2077bd1f3862057f91c112',
                                                          'kind': 'proof_note',
                                                          'pull_request': 1113,
                                                          'availability': 'assessed_main',
                                                          'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_local_ward_coefficients_dec28.md'},
             'overlap_local_ward_force_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_local_ward_force_dec28.md',
                                                   'path': 'n1/research/overlap_adjoint_20261205/overlap_local_ward_force_dec28.md',
                                                   'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                   'blob_sha': '5c22572432142aa9d4785edaaae6d5d1390c8807',
                                                   'kind': 'proof_note',
                                                   'pull_request': 1113,
                                                   'availability': 'assessed_main',
                                                   'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_local_ward_force_dec28.md'},
             'overlap_local_ward_limits_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_local_ward_limits_dec28.md',
                                                    'path': 'n1/research/overlap_adjoint_20261205/overlap_local_ward_limits_dec28.md',
                                                    'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                    'blob_sha': '09e40adbad22748f243e378db158a8379f133ea9',
                                                    'kind': 'proof_note',
                                                    'pull_request': 1113,
                                                    'availability': 'assessed_main',
                                                    'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_local_ward_limits_dec28.md'},
             'overlap_local_ward_count_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_local_ward_count_dec28.md',
                                                   'path': 'n1/research/overlap_adjoint_20261205/overlap_local_ward_count_dec28.md',
                                                   'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                   'blob_sha': '6fe99629fe49e47eff333bb7e856a4a6966047c8',
                                                   'kind': 'proof_note',
                                                   'pull_request': 1113,
                                                   'availability': 'assessed_main',
                                                   'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_local_ward_count_dec28.md'},
             'overlap_local_ward_curvature_paths_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_local_ward_curvature_paths_dec28.md',
                                                             'path': 'n1/research/overlap_adjoint_20261205/overlap_local_ward_curvature_paths_dec28.md',
                                                             'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                             'blob_sha': '151334623f3acf48507d995828297f12dbb144bb',
                                                             'kind': 'proof_note',
                                                             'pull_request': 1113,
                                                             'availability': 'assessed_main',
                                                             'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_local_ward_curvature_paths_dec28.md'},
             'overlap_local_ward_distance_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_local_ward_distance_dec28.md',
                                                      'path': 'n1/research/overlap_adjoint_20261205/overlap_local_ward_distance_dec28.md',
                                                      'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                      'blob_sha': 'e2ebc0a658ad29f2ec5db2085a10679af877c004',
                                                      'kind': 'proof_note',
                                                      'pull_request': 1113,
                                                      'availability': 'assessed_main',
                                                      'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_local_ward_distance_dec28.md'},
             'overlap_local_ward_readings_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_local_ward_readings_dec28.md',
                                                      'path': 'n1/research/overlap_adjoint_20261205/overlap_local_ward_readings_dec28.md',
                                                      'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                      'blob_sha': 'e90368c5a4c856c79242d5b5336c6ac79f386690',
                                                      'kind': 'proof_note',
                                                      'pull_request': 1113,
                                                      'availability': 'assessed_main',
                                                      'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_local_ward_readings_dec28.md'},
             'overlap_local_ward_separated_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_local_ward_separated_dec28.md',
                                                       'path': 'n1/research/overlap_adjoint_20261205/overlap_local_ward_separated_dec28.md',
                                                       'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                       'blob_sha': 'f95ac7e577aa2c0c487724bbaecdda9f9cf1dc55',
                                                       'kind': 'proof_note',
                                                       'pull_request': 1113,
                                                       'availability': 'assessed_main',
                                                       'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_local_ward_separated_dec28.md'},
             'check_overlap_local_ward_dec28.py': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/check_overlap_local_ward_dec28.py',
                                                   'path': 'n1/research/overlap_adjoint_20261205/check_overlap_local_ward_dec28.py',
                                                   'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                   'blob_sha': 'bcca577c2b8c037aa8b67d5a5cada10fe7998168',
                                                   'kind': 'proof_note',
                                                   'pull_request': 1113,
                                                   'availability': 'assessed_main',
                                                   'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/check_overlap_local_ward_dec28.py'},
             'check_overlap_local_ward_force_dec28.py': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/check_overlap_local_ward_force_dec28.py',
                                                         'path': 'n1/research/overlap_adjoint_20261205/check_overlap_local_ward_force_dec28.py',
                                                         'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                         'blob_sha': '83f4cec2c5e764f4d1177ee60a03870958f2a87e',
                                                         'kind': 'proof_note',
                                                         'pull_request': 1113,
                                                         'availability': 'assessed_main',
                                                         'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/check_overlap_local_ward_force_dec28.py'},
             'overlap_absolute_modulus_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_absolute_modulus_dec27.md',
                                                   'path': 'n1/research/overlap_adjoint_20261205/overlap_absolute_modulus_dec27.md',
                                                   'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                   'blob_sha': '64b90e0074fa9b9a9a95203aedb9696c237441f2',
                                                   'kind': 'proof_note',
                                                   'pull_request': 1102,
                                                   'availability': 'assessed_main',
                                                   'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_absolute_modulus_dec27.md'},
             'overlap_absolute_ward_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_absolute_ward_dec27.md',
                                                'path': 'n1/research/overlap_adjoint_20261205/overlap_absolute_ward_dec27.md',
                                                'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                'blob_sha': 'b32307c546a36d3abd8fbba5aa6858bae6acee8d',
                                                'kind': 'proof_note',
                                                'pull_request': 1102,
                                                'availability': 'assessed_main',
                                                'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_absolute_ward_dec27.md'},
             'overlap_absolute_incidence_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_absolute_incidence_dec27.md',
                                                     'path': 'n1/research/overlap_adjoint_20261205/overlap_absolute_incidence_dec27.md',
                                                     'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                     'blob_sha': 'e70debad426b8097ac39889fa02a54cab85f3ee5',
                                                     'kind': 'proof_note',
                                                     'pull_request': 1102,
                                                     'availability': 'assessed_main',
                                                     'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_absolute_incidence_dec27.md'},
             'overlap_absolute_enclosure_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_absolute_enclosure_dec27.md',
                                                     'path': 'n1/research/overlap_adjoint_20261205/overlap_absolute_enclosure_dec27.md',
                                                     'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                     'blob_sha': 'b4239dd7c218e74b7089b2e4cbd1232c3a1701a9',
                                                     'kind': 'proof_note',
                                                     'pull_request': 1102,
                                                     'availability': 'assessed_main',
                                                     'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_absolute_enclosure_dec27.md'},
             'overlap_absolute_affine_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_absolute_affine_dec27.md',
                                                  'path': 'n1/research/overlap_adjoint_20261205/overlap_absolute_affine_dec27.md',
                                                  'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                  'blob_sha': '19657718ceda0f542cd72a61de23152f1ac0c417',
                                                  'kind': 'proof_note',
                                                  'pull_request': 1102,
                                                  'availability': 'assessed_main',
                                                  'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_absolute_affine_dec27.md'},
             'overlap_absolute_vectors_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_absolute_vectors_dec27.md',
                                                   'path': 'n1/research/overlap_adjoint_20261205/overlap_absolute_vectors_dec27.md',
                                                   'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                   'blob_sha': 'b96aca39e44a0c2464a182a26b1a718ab8ea6b2c',
                                                   'kind': 'proof_note',
                                                   'pull_request': 1102,
                                                   'availability': 'assessed_main',
                                                   'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_absolute_vectors_dec27.md'},
             'check_overlap_absolute_dec27.py': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/check_overlap_absolute_dec27.py',
                                                 'path': 'n1/research/overlap_adjoint_20261205/check_overlap_absolute_dec27.py',
                                                 'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                 'blob_sha': '8987e05e26e1766edb088cf73b08e12c01961114',
                                                 'kind': 'proof_note',
                                                 'pull_request': 1102,
                                                 'availability': 'assessed_main',
                                                 'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/check_overlap_absolute_dec27.py'},
             'overlap_reconstruction_release_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_reconstruction_release_dec27.md',
                                                         'path': 'n1/research/overlap_adjoint_20261205/overlap_reconstruction_release_dec27.md',
                                                         'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                         'blob_sha': '11b7924b4e19107648f7b350fa9fd15cd46f6103',
                                                         'kind': 'proof_note',
                                                         'pull_request': 1104,
                                                         'availability': 'assessed_main',
                                                         'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_reconstruction_release_dec27.md'},
             'overlap_reconstruction_averages_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_reconstruction_averages_dec27.md',
                                                          'path': 'n1/research/overlap_adjoint_20261205/overlap_reconstruction_averages_dec27.md',
                                                          'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                          'blob_sha': '1f1bea2ee7e6304f2bd9331ce4772bb3f89e8c82',
                                                          'kind': 'proof_note',
                                                          'pull_request': 1104,
                                                          'availability': 'assessed_main',
                                                          'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_reconstruction_averages_dec27.md'},
             'overlap_reconstruction_flags_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_reconstruction_flags_dec27.md',
                                                       'path': 'n1/research/overlap_adjoint_20261205/overlap_reconstruction_flags_dec27.md',
                                                       'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                       'blob_sha': '20425d033cd506c5ce9755a855d68beb6de9c5d3',
                                                       'kind': 'proof_note',
                                                       'pull_request': 1104,
                                                       'availability': 'assessed_main',
                                                       'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_reconstruction_flags_dec27.md'},
             'overlap_reconstruction_gauge_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_reconstruction_gauge_dec27.md',
                                                       'path': 'n1/research/overlap_adjoint_20261205/overlap_reconstruction_gauge_dec27.md',
                                                       'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                       'blob_sha': 'fb0e5f8981cf2e1048ae598790fa05f0cf3d3c9a',
                                                       'kind': 'proof_note',
                                                       'pull_request': 1104,
                                                       'availability': 'assessed_main',
                                                       'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_reconstruction_gauge_dec27.md'},
             'overlap_reconstruction_tied_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_reconstruction_tied_dec27.md',
                                                      'path': 'n1/research/overlap_adjoint_20261205/overlap_reconstruction_tied_dec27.md',
                                                      'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                      'blob_sha': '044669d66363ac6297c56219124327b2c4d32600',
                                                      'kind': 'proof_note',
                                                      'pull_request': 1104,
                                                      'availability': 'assessed_main',
                                                      'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_reconstruction_tied_dec27.md'},
             'overlap_reconstruction_windows_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_reconstruction_windows_dec27.md',
                                                         'path': 'n1/research/overlap_adjoint_20261205/overlap_reconstruction_windows_dec27.md',
                                                         'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                         'blob_sha': 'fa426851e80e9e05ddf72b0c772392007ab00435',
                                                         'kind': 'proof_note',
                                                         'pull_request': 1104,
                                                         'availability': 'assessed_main',
                                                         'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_reconstruction_windows_dec27.md'},
             'check_overlap_reconstruction_dec27.py': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/check_overlap_reconstruction_dec27.py',
                                                       'path': 'n1/research/overlap_adjoint_20261205/check_overlap_reconstruction_dec27.py',
                                                       'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                       'blob_sha': 'cf3afba619b6a00f13e3db754a68a070bf58e644',
                                                       'kind': 'proof_note',
                                                       'pull_request': 1104,
                                                       'availability': 'assessed_main',
                                                       'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/check_overlap_reconstruction_dec27.py'},
             'overlap_measured_limits_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_measured_limits_dec28.md',
                                                  'path': 'n1/research/overlap_adjoint_20261205/overlap_measured_limits_dec28.md',
                                                  'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                  'blob_sha': 'd032ce9b9835b93611b90a7210eb0ed6f75eec35',
                                                  'kind': 'proof_note',
                                                  'pull_request': 1106,
                                                  'availability': 'assessed_main',
                                                  'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_measured_limits_dec28.md'},
             'overlap_measured_nested_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_measured_nested_dec27.md',
                                                  'path': 'n1/research/overlap_adjoint_20261205/overlap_measured_nested_dec27.md',
                                                  'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                  'blob_sha': '907afb36d315d9771b3f07f3d11f3f81864091a0',
                                                  'kind': 'proof_note',
                                                  'pull_request': 1106,
                                                  'availability': 'assessed_main',
                                                  'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_measured_nested_dec27.md'},
             'overlap_measured_rays_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_measured_rays_dec27.md',
                                                'path': 'n1/research/overlap_adjoint_20261205/overlap_measured_rays_dec27.md',
                                                'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                'blob_sha': 'd53fcc5eb5320dcacf0f04fe59bc8a1c1563ffb1',
                                                'kind': 'proof_note',
                                                'pull_request': 1106,
                                                'availability': 'assessed_main',
                                                'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_measured_rays_dec27.md'},
             'overlap_measured_contacts_dec27.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_measured_contacts_dec27.md',
                                                    'path': 'n1/research/overlap_adjoint_20261205/overlap_measured_contacts_dec27.md',
                                                    'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                    'blob_sha': '722cd93997c04c61405946de593c9824f0548f09',
                                                    'kind': 'proof_note',
                                                    'pull_request': 1106,
                                                    'availability': 'assessed_main',
                                                    'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_measured_contacts_dec27.md'},
             'check_overlap_measured_paths_dec28.py': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/check_overlap_measured_paths_dec28.py',
                                                       'path': 'n1/research/overlap_adjoint_20261205/check_overlap_measured_paths_dec28.py',
                                                       'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                       'blob_sha': '9eceef5d63e44cce9c59e116464a21c4fa4024bc',
                                                       'kind': 'proof_note',
                                                       'pull_request': 1106,
                                                       'availability': 'assessed_main',
                                                       'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/check_overlap_measured_paths_dec28.py'},
             'overlap_ward_contact_measure_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_ward_contact_measure_dec28.md',
                                                       'path': 'n1/research/overlap_adjoint_20261205/overlap_ward_contact_measure_dec28.md',
                                                       'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                       'blob_sha': 'cd905825f69e26e4fb99b9ab1ba9c2c936f52f3b',
                                                       'kind': 'proof_note',
                                                       'pull_request': 1116,
                                                       'availability': 'assessed_main',
                                                       'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_ward_contact_measure_dec28.md'},
             'overlap_ward_contact_triple_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_ward_contact_triple_dec28.md',
                                                      'path': 'n1/research/overlap_adjoint_20261205/overlap_ward_contact_triple_dec28.md',
                                                      'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                      'blob_sha': 'dda31d028e02d17063eff537620e3fdbbe68ce2a',
                                                      'kind': 'proof_note',
                                                      'pull_request': 1116,
                                                      'availability': 'assessed_main',
                                                      'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_ward_contact_triple_dec28.md'},
             'overlap_ward_physical_tests_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_ward_physical_tests_dec28.md',
                                                      'path': 'n1/research/overlap_adjoint_20261205/overlap_ward_physical_tests_dec28.md',
                                                      'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                      'blob_sha': '0eda90cd6b46283f7976103df5f25e05dc4898c9',
                                                      'kind': 'proof_note',
                                                      'pull_request': 1122,
                                                      'availability': 'assessed_main',
                                                      'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_ward_physical_tests_dec28.md'},
             'overlap_ward_cubic_integral_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_ward_cubic_integral_dec28.md',
                                                      'path': 'n1/research/overlap_adjoint_20261205/overlap_ward_cubic_integral_dec28.md',
                                                      'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                      'blob_sha': '0254d55041ea7663f5e8bf554e9ab6817aecad8d',
                                                      'kind': 'proof_note',
                                                      'pull_request': 1122,
                                                      'availability': 'assessed_main',
                                                      'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_ward_cubic_integral_dec28.md'},
             'overlap_ward_mass_response_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_ward_mass_response_dec28.md',
                                                     'path': 'n1/research/overlap_adjoint_20261205/overlap_ward_mass_response_dec28.md',
                                                     'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                     'blob_sha': 'f35093409b513bee775cb40b777b473c3885dc02',
                                                     'kind': 'proof_note',
                                                     'pull_request': 1122,
                                                     'availability': 'assessed_main',
                                                     'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_ward_mass_response_dec28.md'},
             'overlap_ward_mass_retained_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_ward_mass_retained_dec28.md',
                                                     'path': 'n1/research/overlap_adjoint_20261205/overlap_ward_mass_retained_dec28.md',
                                                     'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                     'blob_sha': '0f259f23f73aeeabee22681076625f26198c4c84',
                                                     'kind': 'proof_note',
                                                     'pull_request': 1122,
                                                     'availability': 'assessed_main',
                                                     'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_ward_mass_retained_dec28.md'},
             'overlap_ward_mass_symbol_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_ward_mass_symbol_dec28.md',
                                                   'path': 'n1/research/overlap_adjoint_20261205/overlap_ward_mass_symbol_dec28.md',
                                                   'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                   'blob_sha': '9db9c35f2e7b8fbd1d67d51eaeb2e98cf2aa3c81',
                                                   'kind': 'proof_note',
                                                   'pull_request': 1122,
                                                   'availability': 'assessed_main',
                                                   'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_ward_mass_symbol_dec28.md'},
             'overlap_ward_mass_transfer_dec28.md': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/overlap_ward_mass_transfer_dec28.md',
                                                     'path': 'n1/research/overlap_adjoint_20261205/overlap_ward_mass_transfer_dec28.md',
                                                     'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                     'blob_sha': 'a66c76080ce8b58b5a012e88bbb7b2cc50997ea6',
                                                     'kind': 'proof_note',
                                                     'pull_request': 1122,
                                                     'availability': 'assessed_main',
                                                     'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/overlap_ward_mass_transfer_dec28.md'},
             'check_overlap_ward_cubic_proof_dec28.py': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/check_overlap_ward_cubic_proof_dec28.py',
                                                         'path': 'n1/research/overlap_adjoint_20261205/check_overlap_ward_cubic_proof_dec28.py',
                                                         'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                         'blob_sha': 'b4752df9a9dbb1f65f3d80725a5c5d0378d64adf',
                                                         'kind': 'proof_note',
                                                         'pull_request': 1122,
                                                         'availability': 'assessed_main',
                                                         'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/check_overlap_ward_cubic_proof_dec28.py'},
             'check_overlap_ward_mass_integral_dec28.py': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/check_overlap_ward_mass_integral_dec28.py',
                                                           'path': 'n1/research/overlap_adjoint_20261205/check_overlap_ward_mass_integral_dec28.py',
                                                           'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                           'blob_sha': '2436fc3f41bacd0079c75c60c986f32a2f095683',
                                                           'kind': 'proof_note',
                                                           'pull_request': 1122,
                                                           'availability': 'assessed_main',
                                                           'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/check_overlap_ward_mass_integral_dec28.py'},
             'check_overlap_ward_mass_symbol_dec28.py': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/check_overlap_ward_mass_symbol_dec28.py',
                                                         'path': 'n1/research/overlap_adjoint_20261205/check_overlap_ward_mass_symbol_dec28.py',
                                                         'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                         'blob_sha': '093e3cddfd606fbd0c51906b547ca30fbe5f8132',
                                                         'kind': 'proof_note',
                                                         'pull_request': 1122,
                                                         'availability': 'assessed_main',
                                                         'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/check_overlap_ward_mass_symbol_dec28.py'},
             'check_overlap_ward_physical_tests_dec28.py': {'id': 'f9433a47e12cd92df7b35e210f1693d0f94c918f:n1/research/overlap_adjoint_20261205/check_overlap_ward_physical_tests_dec28.py',
                                                            'path': 'n1/research/overlap_adjoint_20261205/check_overlap_ward_physical_tests_dec28.py',
                                                            'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                                                            'blob_sha': 'f734b1d8196552f442975e4510acea1569578e89',
                                                            'kind': 'proof_note',
                                                            'pull_request': 1122,
                                                            'availability': 'assessed_main',
                                                            'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9433a47e12cd92df7b35e210f1693d0f94c918f/n1/research/overlap_adjoint_20261205/check_overlap_ward_physical_tests_dec28.py'}},
 'source_main': {'commit': 'f9433a47e12cd92df7b35e210f1693d0f94c918f',
                 'tree': 'b68c7f7236f3a1258e1f8b10d795ba6328db8d93'},
 'refused': ['D01.2', 'E08.2', 'E10.2', 'E12.2']}
REASON_135 = 'Cross-family reviewed completion of existing adjoint overlap E15.2 and E16.2, and reviewed E07.2 partial-grade increase; unchanged criteria, weights, routes and scoring rules.'
# Map 1.36 records one existing signed decision and nothing else: overlap D01.2 moves from
# 1/2 to 3/4. The plan blob fixes every source, section and limit; the rest is stated for reading.
AUTH_136 = {
    'plan_blob': 'a64ce91ee17593e724eba47f7e7d557cd0253cb1',
    'row': ('adjoint_overlap', 'D01.2', '8/5', '1/2', '3/4', 'partial'),
    'families': ('Google Gemini', 'OpenAI GPT-6'),
    'scope': ('window_physical_scope_dec28.md', '6b8f6b09b8dcd8c7216acd75ae0647e31b507072', 1305),
    'receipt': {'kind': 'signed_issue_comment', 'id': 8175491898, 'author_id': 256404220,
                'author_login': 'lbotao399-stack', 'created_at': '2026-12-29T05:29:10Z',
                'updated_at': '2026-12-29T05:29:10Z',
                'comment_record_blob': 'c7955e50b66426d62dbbb22bb651dcbdf5d0b0fe',
                'body_sha256': 'c01c425bf8473a0555aa7ad3e6326530b907b6624ed4f399d80293e7b1e37a8d'},
    'refused': ['E07.2', 'E08.2', 'E10.2', 'E12.2'],
}
AUTH_134 = {'row': {'atom': 'E13.2',
         'route': 'adjoint_overlap',
         'weight': '8/5',
         'prior_grade': '3/4',
         'grade': '1',
         'status': 'complete',
         'grade_basis': 'The original selected physical multi-current distributional hierarchy, including the '
                        'complete original paired current measurement and retained prescription on their '
                        'common domain, has the six antisymmetric equation-source contacts calibrated by '
                        'original inside-integral mixed counterterms. The common replacement and '
                        'event-deletion estimates handle all finitely many coincident, nested, tied and '
                        'crossing collision orders, with same-profile refinement and no separate numerical '
                        'limits of unsubtracted terms. The exact unmodified Ward pull-through of sharp plus '
                        'nonvanishing gamma-trace current supplies the current-current stress, gauge, '
                        'derivative, improvement and surface contacts on the declared e=0 local physical '
                        'domain, and the nonlinear Legendre exchange is retained and compared. Independent '
                        'Google Antigravity (Gemini) third-model-family scientific and rubric review on PR '
                        '#1062, issue comment 8120348280, explicitly ACCEPTS all four unchanged E13.2 clauses. '
                        'This is local distributional data, not new Hilbert-space anticommutators or '
                        'unrestricted separate raw-generator or anomaly completion.',
         'review': 'overlap_original_current_scope_dec27.md',
         'reviewer': 'Google Antigravity Gemini (Google DeepMind)',
         'reviewer_family': 'Google Gemini',
         'author_family': 'OpenAI GPT-6',
         'review_sections': 'Signed AI review PR #1062 issue comment 8120348280 §1 six equation readings, '
                            'original inside-integral counterterm and refinement; §2 all collision orders, '
                            'nonlinear Legendre exchange, complete sharp plus trace Ward and all four '
                            'unchanged frozen E13.2 clauses; explicit conditional upstream hypotheses and held '
                            'adjacent gates. Immutable inspected proof commit and actual merged scope note, '
                            'not an external human review or GitHub submitted review.',
         'review_receipt': {'kind': 'signed_issue_comment',
                            'id': 8120348280,
                            'commit': '92e1021e962cf5cbbd181a5baaa4892b09dde6a8',
                            'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1062#issuecomment-8120348280',
                            'author_id': 256404220,
                            'author_login': 'lbotao399-stack',
                            'inspected_commit': '29fa390443d01d241c27564e7b7f38d890ead01b',
                            'inspected_tree': '5467458963af492bd6360d3afa9d6fedfacca9b7',
                            'comment_record_path': 'n1/milestones/grade_transitions/map_1_34_0_scientific_comment.json',
                            'comment_record_blob': 'c985ffc5907b09be907daccedec9a8b73ec7a74b',
                            'body_sha256': '5e537225add82f75698728d641f0338aec459dcc314b3ee248e9c443d52a0db1',
                            'created_at': '2026-12-27T12:30:19Z',
                            'updated_at': '2026-12-27T12:30:19Z'},
         'proofs': ['check_overlap_original_current_dec27.py',
                    'overlap_original_current_matrix_dec27.md',
                    'overlap_original_current_readings_dec27.md',
                    'overlap_original_current_output_dec27.md',
                    'overlap_original_current_hybrid_dec27.md',
                    'overlap_original_current_events_dec27.md',
                    'overlap_original_current_prescription_dec27.md',
                    'overlap_original_current_ward_dec27.md',
                    'overlap_original_current_generation_dec27.md',
                    'overlap_original_current_four_dec27.md',
                    'overlap_original_current_exchange_dec27.md'],
         'proof_sections': {'check_overlap_original_current_dec27.py': 'Independent finite checker replay, '
                                                                       'exact finite fixture verification '
                                                                       'only, not analytic proof.',
                            'overlap_original_current_matrix_dec27.md': 'Matrix: full sharp and gamma-trace '
                                                                        'current decomposition; original '
                                                                        'source matrix, common selected '
                                                                        'trajectory.',
                            'overlap_original_current_readings_dec27.md': 'Readings (1)–(5): six same-color '
                                                                          'spin-pair equation readings, exact '
                                                                          'inside-integral local counterterm '
                                                                          'and exponential test/actual '
                                                                          'comparison, including same-cell '
                                                                          'axial shift.',
                            'overlap_original_current_output_dec27.md': 'Output (8)–(9): replacement estimates '
                                                                        'at separated, nested and overlapping '
                                                                        'diagonal scales with post-summation '
                                                                        'bound.',
                            'overlap_original_current_hybrid_dec27.md': 'Hybrid: common microscopic/retained '
                                                                        'measured and polynomial source '
                                                                        'comparison in the declared '
                                                                        'prescription.',
                            'overlap_original_current_events_dec27.md': 'Events: uniform spectator-independent '
                                                                        'exhaustion, event deletion and '
                                                                        'crossing cluster control.',
                            'overlap_original_current_prescription_dec27.md': 'Prescription (4)–(6): '
                                                                              'simultaneous renormalized '
                                                                              'original multi-current '
                                                                              'prescription on all finite '
                                                                              'sublists; mesh refinement and '
                                                                              'common contact comparisons.',
                            'overlap_original_current_ward_dec27.md': 'Ward (1)–(3): original centered '
                                                                      'difference and weak Haar pairing, '
                                                                      'complete sharp and flat current '
                                                                      'contact; stress, derivative, '
                                                                      'improvement and surface terms under '
                                                                      'e=0.',
                            'overlap_original_current_generation_dec27.md': 'Generation: full current '
                                                                            'generation and complete physical '
                                                                            'local hierarchy in the same '
                                                                            'prescription.',
                            'overlap_original_current_four_dec27.md': 'Four: weight-four column basis and '
                                                                      'moment-cancelled bump, all defined '
                                                                      'lower and derivative coordinates.',
                            'overlap_original_current_exchange_dec27.md': 'Exchange (3),(6): positive free '
                                                                          'reflected Gram witness, nonzero '
                                                                          'original nonlinear Legendre '
                                                                          'exchange and inside-integral '
                                                                          'cancellation on all sublists.'},
         'hypothesis_checks': ['Same original selected massless adjoint-overlap SU(2) trajectory with '
                               'four-axis AP spin, periodic gauge and trivial center; common original measured '
                               'and retained-level physical local distributional source prescription. '
                               'Conditional on November upstream multiscale pure-gauge inputs and physical e=0 '
                               'vacuum selection #882.',
                               'Readings (1)–(5) compares six same-cell antisymmetric spin-pair equation '
                               'readings in actual original integral, free of invertibility assumption, with '
                               'correct SU(2) factor 1/3 and native source shift. The mixed local '
                               'scalar/bilinear subtraction is inserted inside the original integral and '
                               'preserves axial shift/refinement with all other sources and common '
                               'denominator. No numerical value or separate unsubtracted limit asserted.',
                               'Output and Prescription replacement/deletion estimates, Matrix/Four/Generation '
                               'and Events keep complete sharp and nonvanishing gamma trace, bounded degree '
                               'contact basis, tied, crossing and nested clusters, one spectator-independent '
                               'slow exhaustion; all current multiplicities finite, complete same prescription '
                               'on common physical domain.',
                               'Exchange nonzero positive free reflected two-by-two Gram witness gives genuine '
                               'nonzero exchange, negative restored contact; inside-integral correction '
                               'preserves same nonlinear Legendre prescription across all sublists. Does not '
                               'prove nonzero interacting numerical exchange by finite fixture alone.',
                               'Ward (1)–(3) original centered lattice-current difference and weak Haar collar '
                               'pairing, completed gamma-trace current and identified '
                               'stress/derivative/improvement/contact terms on local e=0 continuum '
                               'distributional hierarchy; gauge and surface terms treated in original physical '
                               'quotient.',
                               'The independent review is the signed third-family Google Gemini AI dispatch '
                               'via original operator GitHub issue comment (not human refereeing), exact '
                               'inspected proof commit and actual merged scope pinned. Independent verifier '
                               'replay PASS reported; finite checkers test finite formulas only.'],
         'excluded_claims': ['No external human peer review, no extra score from checker replay, no unique '
                             'continuum theory or mass gap.',
                             'No new Hilbert-space charge-domain algebra; that is separately accounted in F. '
                             'Local distributional E13.2 result does not complete separate gauge/gluino '
                             'field-equation channels, unmodified defect operator expansion or independent raw '
                             'generator actions.',
                             'No claim of separately limiting unsubtracted counterterms, arbitrary raw '
                             'unpaired microscopic source data outside original common physical domain, or '
                             'numerical contact value inferred solely from a fixed-volume bare calculation.',
                             'All original held clauses D01.2, E07.2, E08.2, E10.2, E12.2, E15.2 and E16.2 '
                             'remain held, with their frozen original acceptance, weights and scopes. No new '
                             'E14.1 displacement, mass gap, or Wilson credit.'],
         'next_action': 'Maintain exact original renormalized multi-current prescription, same physical domain '
                        'and corrections in future Ward/anomaly comparisons; continue the seven held atomic '
                        'obligations independently.'},
 'sources': {'overlap_original_current_scope_dec27.md': {'id': '92e1021e962cf5cbbd181a5baaa4892b09dde6a8:n1/research/overlap_adjoint_20261205/overlap_original_current_scope_dec27.md',
                                                         'path': 'n1/research/overlap_adjoint_20261205/overlap_original_current_scope_dec27.md',
                                                         'commit': '92e1021e962cf5cbbd181a5baaa4892b09dde6a8',
                                                         'blob_sha': 'd11f75647da8decb9f2047ac11797820383bd0c8',
                                                         'kind': 'scope_review',
                                                         'pull_request': 1062,
                                                         'availability': 'assessed_main',
                                                         'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/92e1021e962cf5cbbd181a5baaa4892b09dde6a8/n1/research/overlap_adjoint_20261205/overlap_original_current_scope_dec27.md'},
             'check_overlap_original_current_dec27.py': {'id': '92e1021e962cf5cbbd181a5baaa4892b09dde6a8:n1/research/overlap_adjoint_20261205/check_overlap_original_current_dec27.py',
                                                         'path': 'n1/research/overlap_adjoint_20261205/check_overlap_original_current_dec27.py',
                                                         'commit': '92e1021e962cf5cbbd181a5baaa4892b09dde6a8',
                                                         'blob_sha': '081c39b81864cab572cdd00d4c8d673b21736fd4',
                                                         'kind': 'proof_note',
                                                         'pull_request': 1062,
                                                         'availability': 'assessed_main',
                                                         'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/92e1021e962cf5cbbd181a5baaa4892b09dde6a8/n1/research/overlap_adjoint_20261205/check_overlap_original_current_dec27.py'},
             'overlap_original_current_matrix_dec27.md': {'id': '29fa390443d01d241c27564e7b7f38d890ead01b:n1/research/overlap_adjoint_20261205/overlap_original_current_matrix_dec27.md',
                                                          'path': 'n1/research/overlap_adjoint_20261205/overlap_original_current_matrix_dec27.md',
                                                          'commit': '29fa390443d01d241c27564e7b7f38d890ead01b',
                                                          'blob_sha': 'acf29996bf35b5d5b40bd7b2b3ae0c87598527e7',
                                                          'kind': 'proof_note',
                                                          'pull_request': 1062,
                                                          'availability': 'assessed_main',
                                                          'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/29fa390443d01d241c27564e7b7f38d890ead01b/n1/research/overlap_adjoint_20261205/overlap_original_current_matrix_dec27.md'},
             'overlap_original_current_readings_dec27.md': {'id': '29fa390443d01d241c27564e7b7f38d890ead01b:n1/research/overlap_adjoint_20261205/overlap_original_current_readings_dec27.md',
                                                            'path': 'n1/research/overlap_adjoint_20261205/overlap_original_current_readings_dec27.md',
                                                            'commit': '29fa390443d01d241c27564e7b7f38d890ead01b',
                                                            'blob_sha': '5664d2ed2b2f56c73257681c776f70dff3fe18a6',
                                                            'kind': 'proof_note',
                                                            'pull_request': 1062,
                                                            'availability': 'assessed_main',
                                                            'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/29fa390443d01d241c27564e7b7f38d890ead01b/n1/research/overlap_adjoint_20261205/overlap_original_current_readings_dec27.md'},
             'overlap_original_current_output_dec27.md': {'id': '29fa390443d01d241c27564e7b7f38d890ead01b:n1/research/overlap_adjoint_20261205/overlap_original_current_output_dec27.md',
                                                          'path': 'n1/research/overlap_adjoint_20261205/overlap_original_current_output_dec27.md',
                                                          'commit': '29fa390443d01d241c27564e7b7f38d890ead01b',
                                                          'blob_sha': '147d23e999d9203fc71e0d7b3c264754b653770a',
                                                          'kind': 'proof_note',
                                                          'pull_request': 1062,
                                                          'availability': 'assessed_main',
                                                          'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/29fa390443d01d241c27564e7b7f38d890ead01b/n1/research/overlap_adjoint_20261205/overlap_original_current_output_dec27.md'},
             'overlap_original_current_hybrid_dec27.md': {'id': '29fa390443d01d241c27564e7b7f38d890ead01b:n1/research/overlap_adjoint_20261205/overlap_original_current_hybrid_dec27.md',
                                                          'path': 'n1/research/overlap_adjoint_20261205/overlap_original_current_hybrid_dec27.md',
                                                          'commit': '29fa390443d01d241c27564e7b7f38d890ead01b',
                                                          'blob_sha': '447ccfffabbbf4103f96167ce1f398de064e2c30',
                                                          'kind': 'proof_note',
                                                          'pull_request': 1062,
                                                          'availability': 'assessed_main',
                                                          'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/29fa390443d01d241c27564e7b7f38d890ead01b/n1/research/overlap_adjoint_20261205/overlap_original_current_hybrid_dec27.md'},
             'overlap_original_current_events_dec27.md': {'id': '29fa390443d01d241c27564e7b7f38d890ead01b:n1/research/overlap_adjoint_20261205/overlap_original_current_events_dec27.md',
                                                          'path': 'n1/research/overlap_adjoint_20261205/overlap_original_current_events_dec27.md',
                                                          'commit': '29fa390443d01d241c27564e7b7f38d890ead01b',
                                                          'blob_sha': '066f39f36f9cdcb43d754ad9b3caa4b87225b948',
                                                          'kind': 'proof_note',
                                                          'pull_request': 1062,
                                                          'availability': 'assessed_main',
                                                          'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/29fa390443d01d241c27564e7b7f38d890ead01b/n1/research/overlap_adjoint_20261205/overlap_original_current_events_dec27.md'},
             'overlap_original_current_prescription_dec27.md': {'id': '29fa390443d01d241c27564e7b7f38d890ead01b:n1/research/overlap_adjoint_20261205/overlap_original_current_prescription_dec27.md',
                                                                'path': 'n1/research/overlap_adjoint_20261205/overlap_original_current_prescription_dec27.md',
                                                                'commit': '29fa390443d01d241c27564e7b7f38d890ead01b',
                                                                'blob_sha': 'ead8c229f462735691838a261f357c34e3747886',
                                                                'kind': 'proof_note',
                                                                'pull_request': 1062,
                                                                'availability': 'assessed_main',
                                                                'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/29fa390443d01d241c27564e7b7f38d890ead01b/n1/research/overlap_adjoint_20261205/overlap_original_current_prescription_dec27.md'},
             'overlap_original_current_ward_dec27.md': {'id': '29fa390443d01d241c27564e7b7f38d890ead01b:n1/research/overlap_adjoint_20261205/overlap_original_current_ward_dec27.md',
                                                        'path': 'n1/research/overlap_adjoint_20261205/overlap_original_current_ward_dec27.md',
                                                        'commit': '29fa390443d01d241c27564e7b7f38d890ead01b',
                                                        'blob_sha': '5ebe06f7204ec638758fd011d6a364b08e2ecc68',
                                                        'kind': 'proof_note',
                                                        'pull_request': 1062,
                                                        'availability': 'assessed_main',
                                                        'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/29fa390443d01d241c27564e7b7f38d890ead01b/n1/research/overlap_adjoint_20261205/overlap_original_current_ward_dec27.md'},
             'overlap_original_current_generation_dec27.md': {'id': '29fa390443d01d241c27564e7b7f38d890ead01b:n1/research/overlap_adjoint_20261205/overlap_original_current_generation_dec27.md',
                                                              'path': 'n1/research/overlap_adjoint_20261205/overlap_original_current_generation_dec27.md',
                                                              'commit': '29fa390443d01d241c27564e7b7f38d890ead01b',
                                                              'blob_sha': '45c85c32ba057f1bd0a1e7540d0cdb6a89bf64a1',
                                                              'kind': 'proof_note',
                                                              'pull_request': 1062,
                                                              'availability': 'assessed_main',
                                                              'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/29fa390443d01d241c27564e7b7f38d890ead01b/n1/research/overlap_adjoint_20261205/overlap_original_current_generation_dec27.md'},
             'overlap_original_current_four_dec27.md': {'id': '29fa390443d01d241c27564e7b7f38d890ead01b:n1/research/overlap_adjoint_20261205/overlap_original_current_four_dec27.md',
                                                        'path': 'n1/research/overlap_adjoint_20261205/overlap_original_current_four_dec27.md',
                                                        'commit': '29fa390443d01d241c27564e7b7f38d890ead01b',
                                                        'blob_sha': 'bb8b8165a172ced83decfb314c9997e7bf02706b',
                                                        'kind': 'proof_note',
                                                        'pull_request': 1062,
                                                        'availability': 'assessed_main',
                                                        'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/29fa390443d01d241c27564e7b7f38d890ead01b/n1/research/overlap_adjoint_20261205/overlap_original_current_four_dec27.md'},
             'overlap_original_current_exchange_dec27.md': {'id': '29fa390443d01d241c27564e7b7f38d890ead01b:n1/research/overlap_adjoint_20261205/overlap_original_current_exchange_dec27.md',
                                                            'path': 'n1/research/overlap_adjoint_20261205/overlap_original_current_exchange_dec27.md',
                                                            'commit': '29fa390443d01d241c27564e7b7f38d890ead01b',
                                                            'blob_sha': '1904ba197dab1fed14f0a06c1fde489272d7218d',
                                                            'kind': 'proof_note',
                                                            'pull_request': 1062,
                                                            'availability': 'assessed_main',
                                                            'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/29fa390443d01d241c27564e7b7f38d890ead01b/n1/research/overlap_adjoint_20261205/overlap_original_current_exchange_dec27.md'}},
 'source_main': {'commit': '0d9f05203b3f9541830535dd9acb488aef6368af',
                 'tree': '0cf44c018727890f548494783c5cb69fa5fa7d65'}}
HELD_134 = ['D01.2', 'E07.2', 'E08.2', 'E10.2', 'E12.2', 'E15.2', 'E16.2']
WEIGHTS_134 = {"E13.2": F(8,5)}
COMPLETION_134_REASON = 'Cross-family reviewed completion of existing adjoint overlap E13.2 on the unchanged original multi-current local distributional contact prescription; no criterion, weight, route, or scoring-rule change.'
AUTH_133 = {'row': {'atom': 'E14.2',
         'route': 'adjoint_overlap',
         'weight': '4/5',
         'prior_grade': '3/4',
         'grade': '1',
         'status': 'complete',
         'grade_basis': 'On the same selected massless all-four-axis AP common continuum of retained D10.2 '
                        'polynomial and measured words, construct the normalized local stress tensor Θ=rΘ¹ by '
                        'unit translation flux, identify the allowed two improvement directions (dimension at '
                        'most four, symmetric representative fixed by flux), prove insertion translation Ward '
                        'identities with local bounded-degree product-determined contacts and rigid measured '
                        'graph-frame translation, and identify the averaged integrated stress action with the '
                        'actual reconstructed translation generators H,P by the common graph core and strong '
                        'resolvent limits. The physical supersymmetry vacuum-energy normalization is m=−ae=0 '
                        'from Algebra (23) and Energy (25), with its separately accepted cross-family review '
                        '6512288511 on PR #882; shifting the reconstructed H alone is not sufficient. '
                        'Independent signed Claude Opus 5.6 PR #1048 explicitly accepts E14.2 against its '
                        'unchanged text and the scope of §§3–4. No separate edge deformation or '
                        'lattice-displacement comparison is implied.',
         'review': 'overlap_joint_stress_cross_family_review_dec27.md',
         'reviewer': 'Claude Opus 5.6 (Anthropic)',
         'reviewer_family': 'Anthropic Claude',
         'author_family': 'OpenAI GPT-6',
         'review_sections': '§1 exact thirteen proof pins and independence; §2 all frozen clauses; §3 rigid '
                            'measured-graph and E14.1 displacement scope; §4 limits and six clarifications '
                            'including actual e=0 by Algebra (23), Energy (25); §5 finite checks only.',
         'review_receipt': {'kind': 'signed_pull_request',
                            'id': 6075890006,
                            'commit': '477ae46957d6b01bf84b38ed5d959f50e9bd54b3',
                            'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1048',
                            'author_id': 256404220,
                            'author_login': 'lbotao399-stack'},
         'proofs': ['overlap_joint_stress_freedom_dec27.md',
                    'overlap_joint_stress_jets_dec27.md',
                    'overlap_joint_stress_transport_dec27.md',
                    'overlap_joint_stress_symmetric_dec27.md',
                    'overlap_joint_stress_measured_dec27.md',
                    'overlap_joint_stress_real_dec27.md',
                    'overlap_joint_stress_polarization_dec27.md',
                    'overlap_joint_stress_strip_dec27.md',
                    'overlap_joint_stress_ends_dec27.md',
                    'overlap_joint_stress_surface_dec27.md',
                    'overlap_joint_stress_prepared_dec27.md',
                    'overlap_joint_stress_filter_dec27.md',
                    'overlap_joint_stress_uniform_dec27.md'],
         'proof_sections': {'overlap_joint_stress_freedom_dec27.md': 'Freedom (2)–(4), §4: unit translation '
                                                                     'flux, two improvements, dimension ≤4, '
                                                                     'symmetry and mean-zero stress '
                                                                     'normalization.',
                            'overlap_joint_stress_jets_dec27.md': 'Jets (1)–(5): normal-derivative contact '
                                                                  'expansion, complete product-determined '
                                                                  'contacts on polynomial fields.',
                            'overlap_joint_stress_transport_dec27.md': 'Transport (2)–(4): triangular '
                                                                       'normal-coordinate/position '
                                                                       'transformation, physical spin rotation '
                                                                       'and Ward contact transport.',
                            'overlap_joint_stress_symmetric_dec27.md': 'Symmetric (1),(3)–(5): covariant '
                                                                       'symmetric tensor contact choice; '
                                                                       'homogeneous freedoms at degree 2,3.',
                            'overlap_joint_stress_measured_dec27.md': 'Measured (1),(3): joint retained-level '
                                                                      'measured and polynomial hierarchy, '
                                                                      'rigid graph-frame insertion '
                                                                      'translation; no edge deformation.',
                            'overlap_joint_stress_real_dec27.md': 'Real §§1–4: energy-bounded words, averaged '
                                                                  'stress flux signs and translation action, '
                                                                  'time support below R/4.',
                            'overlap_joint_stress_polarization_dec27.md': 'Polarization: full off-diagonal '
                                                                          'extension and common reflected '
                                                                          'semigroup tests.',
                            'overlap_joint_stress_strip_dec27.md': 'Strip §2: analytic strip, positive support '
                                                                   'margin R/4−rho_E with R>8rho_E.',
                            'overlap_joint_stress_ends_dec27.md': 'Ends: endpoint moments and uniformly '
                                                                  'controlled averaged stress insertion.',
                            'overlap_joint_stress_surface_dec27.md': 'Surface: spatially and temporally '
                                                                     'averaged flux convergence on common core '
                                                                     'to actual H,P.',
                            'overlap_joint_stress_prepared_dec27.md': 'Prepared §2: prepared local core and '
                                                                      'strong/resolvent limit; zero mean '
                                                                      'tensor tied to HΩ=0.',
                            'overlap_joint_stress_filter_dec27.md': 'Filter: common energy graph core and '
                                                                    'spectral localization.',
                            'overlap_joint_stress_uniform_dec27.md': 'Uniform: uniform stress/translation '
                                                                     'estimates, strong resolvent '
                                                                     'identification without assuming '
                                                                     'commutation of finite operators.'},
         'hypothesis_checks': ['Same original massless adjoint-overlap SU(2) fitted family, Selection (1)–(3), '
                               'almost every reference coupling on the selected cutoffs and periods; all four '
                               'antiperiodic spin axes and trivial center background, common retained D10.2 '
                               'and D08 continuum functional. Conditional on the cited packets and November '
                               'inputs.',
                               'Θ=rΘ¹ in the common functional has unit translation flux. Freedom (2) '
                               'classifies dimension-at-most-four improvements: y₁ imaginary and y₃ real for '
                               'reflection covariance, with two free improvement numbers and the independent '
                               'covariant contact choice K. A symmetric representative is fixed by flux and '
                               'short-distance comparison. Symmetric K homogeneous contact freedom has '
                               'dimensions 20 and 60 at degrees 2 and 3, not uniqueness there.',
                               'Jets (1)–(5), Transport and Symmetric give bounded-degree local contacts '
                               'determined by the products, including normal derivatives and frame spin '
                               'generators. Rotation covariance is simple for T°; T uses Transport change of '
                               'variables. Measured (3) translates the whole retained graph/frame insertion; '
                               'measured coefficient measure is outside the polynomial functional and '
                               'independent of its positions.',
                               'Real, Surface, Prepared, Filter and Uniform identify the averaged integral '
                               'T00=−Θ44, T0j=iΘ4j with reconstructed H≥0,P on the exact preserved common '
                               'core, strong and strong-resolvent limits. Real §4 uses Operators Thm2, Real §3 '
                               'tν is Ward §3; Euclidean time support below one quarter. Strip §2 margin '
                               'R/4−rho_E requires R>8rho_E.',
                               'Vacuum clause specifically physical local current bracket m=−ae=0 by Algebra '
                               '(23), Energy (25), not merely shifting H to annihilate Ω. Energy uses color '
                               'flux and periodic spin at fixed period via lifts; prior OpenAI cross-family PR '
                               '#882 review 6512288511 accepted Lemma2. The thirteen proof review does not '
                               're-audit every antecedent packet or the November input.'],
         'excluded_claims': ['No uniqueness of continuum limit, no unique vacuum sector and no mass gap. '
                             'Almost every reference coupling, only selected cutoffs and periods.',
                             'No separate independent motion of measured-graph edges, no renormalized loop '
                             'Ward identity, no arbitrary microscopic raw-at-N measured source. The direct '
                             'identity for rigid insertion translation is the declared retained hierarchy, not '
                             'a wider deformation theorem.',
                             'No comparison with lattice displacement E14.1 or identification of separate '
                             'finite-lattice stress pieces at mass zero. E14.1 has its distinct massive '
                             'coupling sequence; if the wider displacement/edge-deformation interpretation '
                             'were required, review is HOLD.',
                             'Contacts are local, bounded-degree and determined by products, but no numerical '
                             'contact is computed. Freedom classification dimension at most four. Finite '
                             'checker 1329 exact comparisons tests no estimate.',
                             'No additional credit for E08/E10/E12/E13/E16, or any other held criterion. No '
                             'reassessment of D08, D06.2 or others, unchanged rubric and weights.'],
         'next_action': 'Keep the same selected physical stress/translation and vacuum normalization. Continue '
                        'held D01.2, E07.2, E08.2, E10.2, E12.2, E13.2, E15.2 and E16.2 independently; '
                        'separate measured edge deformation and E14.1 lattice-displacement comparison remain '
                        'outside E14.2 credit.'},
 'sources': {'overlap_joint_stress_freedom_dec27.md': {'id': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f:n1/research/overlap_adjoint_20261205/overlap_joint_stress_freedom_dec27.md',
                                                       'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_stress_freedom_dec27.md',
                                                       'commit': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f',
                                                       'blob_sha': '556ddf606ea744dcd424d074ad8f2401c87b7893',
                                                       'kind': 'proof_note',
                                                       'pull_request': 1014,
                                                       'availability': 'assessed_main',
                                                       'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f/n1/research/overlap_adjoint_20261205/overlap_joint_stress_freedom_dec27.md'},
             'overlap_joint_stress_jets_dec27.md': {'id': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f:n1/research/overlap_adjoint_20261205/overlap_joint_stress_jets_dec27.md',
                                                    'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_stress_jets_dec27.md',
                                                    'commit': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f',
                                                    'blob_sha': '9ed6805a35efc5960c8a3c0f82d055fb0dea1b38',
                                                    'kind': 'proof_note',
                                                    'pull_request': 1014,
                                                    'availability': 'assessed_main',
                                                    'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f/n1/research/overlap_adjoint_20261205/overlap_joint_stress_jets_dec27.md'},
             'overlap_joint_stress_transport_dec27.md': {'id': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f:n1/research/overlap_adjoint_20261205/overlap_joint_stress_transport_dec27.md',
                                                         'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_stress_transport_dec27.md',
                                                         'commit': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f',
                                                         'blob_sha': '6dd0765ca4a57fba179b3266357d5bb04c8edb5f',
                                                         'kind': 'proof_note',
                                                         'pull_request': 1014,
                                                         'availability': 'assessed_main',
                                                         'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f/n1/research/overlap_adjoint_20261205/overlap_joint_stress_transport_dec27.md'},
             'overlap_joint_stress_symmetric_dec27.md': {'id': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f:n1/research/overlap_adjoint_20261205/overlap_joint_stress_symmetric_dec27.md',
                                                         'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_stress_symmetric_dec27.md',
                                                         'commit': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f',
                                                         'blob_sha': '96c925efc533d89c3d398527d501033624f470b0',
                                                         'kind': 'proof_note',
                                                         'pull_request': 1014,
                                                         'availability': 'assessed_main',
                                                         'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f/n1/research/overlap_adjoint_20261205/overlap_joint_stress_symmetric_dec27.md'},
             'overlap_joint_stress_measured_dec27.md': {'id': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f:n1/research/overlap_adjoint_20261205/overlap_joint_stress_measured_dec27.md',
                                                        'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_stress_measured_dec27.md',
                                                        'commit': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f',
                                                        'blob_sha': '4ce4f2a83f8b636b03723e37bc880a1b0f563936',
                                                        'kind': 'proof_note',
                                                        'pull_request': 1014,
                                                        'availability': 'assessed_main',
                                                        'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f/n1/research/overlap_adjoint_20261205/overlap_joint_stress_measured_dec27.md'},
             'overlap_joint_stress_real_dec27.md': {'id': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f:n1/research/overlap_adjoint_20261205/overlap_joint_stress_real_dec27.md',
                                                    'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_stress_real_dec27.md',
                                                    'commit': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f',
                                                    'blob_sha': '2963efb39779780601048ba6d19fcc145df15187',
                                                    'kind': 'proof_note',
                                                    'pull_request': 1014,
                                                    'availability': 'assessed_main',
                                                    'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f/n1/research/overlap_adjoint_20261205/overlap_joint_stress_real_dec27.md'},
             'overlap_joint_stress_polarization_dec27.md': {'id': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f:n1/research/overlap_adjoint_20261205/overlap_joint_stress_polarization_dec27.md',
                                                            'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_stress_polarization_dec27.md',
                                                            'commit': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f',
                                                            'blob_sha': 'b06d62a15c79d3fa6c583de635cfc99502ed052b',
                                                            'kind': 'proof_note',
                                                            'pull_request': 1014,
                                                            'availability': 'assessed_main',
                                                            'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f/n1/research/overlap_adjoint_20261205/overlap_joint_stress_polarization_dec27.md'},
             'overlap_joint_stress_strip_dec27.md': {'id': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f:n1/research/overlap_adjoint_20261205/overlap_joint_stress_strip_dec27.md',
                                                     'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_stress_strip_dec27.md',
                                                     'commit': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f',
                                                     'blob_sha': '40c69c612a2e1a577b0d0947da0c7f0fe7b9f679',
                                                     'kind': 'proof_note',
                                                     'pull_request': 1014,
                                                     'availability': 'assessed_main',
                                                     'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f/n1/research/overlap_adjoint_20261205/overlap_joint_stress_strip_dec27.md'},
             'overlap_joint_stress_ends_dec27.md': {'id': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f:n1/research/overlap_adjoint_20261205/overlap_joint_stress_ends_dec27.md',
                                                    'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_stress_ends_dec27.md',
                                                    'commit': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f',
                                                    'blob_sha': '70b2c09524ae103d6f4f09968730a8ff6917d5c0',
                                                    'kind': 'proof_note',
                                                    'pull_request': 1014,
                                                    'availability': 'assessed_main',
                                                    'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f/n1/research/overlap_adjoint_20261205/overlap_joint_stress_ends_dec27.md'},
             'overlap_joint_stress_surface_dec27.md': {'id': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f:n1/research/overlap_adjoint_20261205/overlap_joint_stress_surface_dec27.md',
                                                       'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_stress_surface_dec27.md',
                                                       'commit': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f',
                                                       'blob_sha': '017fbb06adc8c1a9036107fe507a005e3f1ee0c5',
                                                       'kind': 'proof_note',
                                                       'pull_request': 1014,
                                                       'availability': 'assessed_main',
                                                       'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f/n1/research/overlap_adjoint_20261205/overlap_joint_stress_surface_dec27.md'},
             'overlap_joint_stress_prepared_dec27.md': {'id': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f:n1/research/overlap_adjoint_20261205/overlap_joint_stress_prepared_dec27.md',
                                                        'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_stress_prepared_dec27.md',
                                                        'commit': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f',
                                                        'blob_sha': '9968e811981bda7224672023d0c50c130cc34489',
                                                        'kind': 'proof_note',
                                                        'pull_request': 1014,
                                                        'availability': 'assessed_main',
                                                        'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f/n1/research/overlap_adjoint_20261205/overlap_joint_stress_prepared_dec27.md'},
             'overlap_joint_stress_filter_dec27.md': {'id': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f:n1/research/overlap_adjoint_20261205/overlap_joint_stress_filter_dec27.md',
                                                      'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_stress_filter_dec27.md',
                                                      'commit': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f',
                                                      'blob_sha': 'aa3664da5e10754451ca3e77d5b57a7651e5b7f6',
                                                      'kind': 'proof_note',
                                                      'pull_request': 1014,
                                                      'availability': 'assessed_main',
                                                      'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f/n1/research/overlap_adjoint_20261205/overlap_joint_stress_filter_dec27.md'},
             'overlap_joint_stress_uniform_dec27.md': {'id': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f:n1/research/overlap_adjoint_20261205/overlap_joint_stress_uniform_dec27.md',
                                                       'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_stress_uniform_dec27.md',
                                                       'commit': '8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f',
                                                       'blob_sha': 'a75ececd62d3174de146215912c010306ad13002',
                                                       'kind': 'proof_note',
                                                       'pull_request': 1014,
                                                       'availability': 'assessed_main',
                                                       'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8fdb7375d7aed6fbe3fbeacd5bd6b2e1e392685f/n1/research/overlap_adjoint_20261205/overlap_joint_stress_uniform_dec27.md'},
             'overlap_joint_stress_cross_family_review_dec27.md': {'id': '477ae46957d6b01bf84b38ed5d959f50e9bd54b3:n1/research/overlap_adjoint_20261205/overlap_joint_stress_cross_family_review_dec27.md',
                                                                   'path': 'n1/research/overlap_adjoint_20261205/overlap_joint_stress_cross_family_review_dec27.md',
                                                                   'commit': '477ae46957d6b01bf84b38ed5d959f50e9bd54b3',
                                                                   'blob_sha': 'a14f206c181603a4bec278803a3d6655df054a85',
                                                                   'kind': 'scope_review',
                                                                   'pull_request': 1048,
                                                                   'availability': 'assessed_main',
                                                                   'url': 'https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/477ae46957d6b01bf84b38ed5d959f50e9bd54b3/n1/research/overlap_adjoint_20261205/overlap_joint_stress_cross_family_review_dec27.md'}},
 'source_main': {'commit': '3e9bccbcc84468cb37424a469b00f86a9324d0b5',
                 'tree': '6de4b00ece1c8b6cd606095efc315c7beb4d52cb'}}
HELD_133 = ['D01.2', 'E07.2', 'E08.2', 'E10.2', 'E12.2', 'E13.2', 'E15.2', 'E16.2']
WEIGHTS_133 = {"E14.2": F(4,5)}
COMPLETION_133_REASON = 'Cross-family reviewed completion of existing adjoint overlap E14.2 on the same retained physical stress/translation and vacuum normalization scope; no criterion, weight, route, or scoring-rule change.'
AUTH_132 = {'D06.2': {'proofs': {'b6a91e1520ef1d338db34ef91100a82d0d61d0fd:n1/research/overlap_adjoint_20261205/overlap_joint_covariance_joint_dec27.md': ('9fa47ef5e44830ca1cd6a6b248637c0a923896e0',
                                                                                                                                                1006,
                                                                                                                                                'Joint '
                                                                                                                                                '(3),(5),(6): '
                                                                                                                                                'common '
                                                                                                                                                'measured-plus-polynomial '
                                                                                                                                                'covariance, '
                                                                                                                                                'original '
                                                                                                                                                'graph '
                                                                                                                                                'motion, '
                                                                                                                                                'spinors, '
                                                                                                                                                'reflection '
                                                                                                                                                'and '
                                                                                                                                                'coincident '
                                                                                                                                                'physical '
                                                                                                                                                'labels.'),
                      'b6a91e1520ef1d338db34ef91100a82d0d61d0fd:n1/research/overlap_adjoint_20261205/overlap_joint_covariance_kinetic_dec27.md': ('612c8fbb85fac94eef307cd577088132d65c9a2d',
                                                                                                                                                  1006,
                                                                                                                                                  'Kinetic '
                                                                                                                                                  '(1)–(4): '
                                                                                                                                                  'signed '
                                                                                                                                                  'permutation '
                                                                                                                                                  'and '
                                                                                                                                                  'reflection '
                                                                                                                                                  'constraints, '
                                                                                                                                                  'gauge '
                                                                                                                                                  'and '
                                                                                                                                                  'wave '
                                                                                                                                                  'coefficients '
                                                                                                                                                  'and '
                                                                                                                                                  'source '
                                                                                                                                                  'mixing.'),
                      'b6a91e1520ef1d338db34ef91100a82d0d61d0fd:n1/research/overlap_adjoint_20261205/overlap_joint_covariance_evaluation_dec27.md': ('b05723c06ecd352845b0eed53e1d945ec387f16e',
                                                                                                                                                     1006,
                                                                                                                                                     'Evaluation '
                                                                                                                                                     '§§1–4: '
                                                                                                                                                     'actual '
                                                                                                                                                     'source '
                                                                                                                                                     'hierarchy '
                                                                                                                                                     'and '
                                                                                                                                                     'common '
                                                                                                                                                     'measuring '
                                                                                                                                                     'graph '
                                                                                                                                                     'including '
                                                                                                                                                     'disjoint '
                                                                                                                                                     'frames.')},
           'review': ('754eea2c4b9c14db782458d6327b57c6cce539cb:n1/research/overlap_adjoint_20261205/map132-frozen-review-D06-2-dec27.md',
                      'e19e58766440ccf6eca75ec728f8c8da3411f7d5',
                      1011,
                      6518851210,
                      'Claude Opus 5.6',
                      'Anthropic Claude',
                      'OpenAI GPT-6',
                      'D06.2 — ACCEPT, unchanged criterion; original #1009 §4, exact recorder of signed scope.')},
 'D11': {'proofs': {'754eea2c4b9c14db782458d6327b57c6cce539cb:n1/research/overlap_adjoint_20261205/map132-paired-D05-witness-adoption-dec27.md': ('009244cf2e9a8c814fc7123ed877f5c8fb36cf16',
                                                                                                                                                  1011,
                                                                                                                                                  'Additional '
                                                                                                                                                  'paired '
                                                                                                                                                  'witness, '
                                                                                                                                                  'both '
                                                                                                                                                  'numbered '
                                                                                                                                                  'tests '
                                                                                                                                                  'and '
                                                                                                                                                  'retained '
                                                                                                                                                  'D05 '
                                                                                                                                                  'record; '
                                                                                                                                                  'exact '
                                                                                                                                                  'fixed '
                                                                                                                                                  'labels '
                                                                                                                                                  'and '
                                                                                                                                                  'margins.'),
                    '754eea2c4b9c14db782458d6327b57c6cce539cb:n1/research/overlap_adjoint_20261205/D11-fixed-Wick-witness-profile-and-generalized-Gaussian-dec27.md': ('b7443e94b88c687b01a02799cfc41acdc322ad31',
                                                                                                                                                                       1011,
                                                                                                                                                                       '§§1–6: '
                                                                                                                                                                       'fixed '
                                                                                                                                                                       'six '
                                                                                                                                                                       'labels, '
                                                                                                                                                                       'selected-period '
                                                                                                                                                                       'convergence, '
                                                                                                                                                                       'fixed '
                                                                                                                                                                       'profiles, '
                                                                                                                                                                       'complex '
                                                                                                                                                                       'zero '
                                                                                                                                                                       'set '
                                                                                                                                                                       'and '
                                                                                                                                                                       'generalized '
                                                                                                                                                                       'Gaussian '
                                                                                                                                                                       'comparison.'),
                    '754eea2c4b9c14db782458d6327b57c6cce539cb:n1/research/overlap_adjoint_20261205/D11-fixed-Wick-cumulant-root-independent-check-dec27.md': ('d743d46bdef4f710fd11b6b69177990b22ae9233',
                                                                                                                                                              1011,
                                                                                                                                                              'Exact '
                                                                                                                                                              'independent '
                                                                                                                                                              'free '
                                                                                                                                                              'four-mass '
                                                                                                                                                              'cumulant '
                                                                                                                                                              'coefficient '
                                                                                                                                                              'and '
                                                                                                                                                              'complementary '
                                                                                                                                                              'I_J '
                                                                                                                                                              '|κ4| '
                                                                                                                                                              'comparison.'),
                    'b6a91e1520ef1d338db34ef91100a82d0d61d0fd:n1/research/overlap_adjoint_20261205/overlap_joint_covariance_data_dec27.md': ('efae74d7d14096fb82149bdeb433fd558727ba3b',
                                                                                                                                             1006,
                                                                                                                                             'Data '
                                                                                                                                             '(1),(4), '
                                                                                                                                             '§§3–4: '
                                                                                                                                             'normalization, '
                                                                                                                                             'fixed '
                                                                                                                                             'fields/test '
                                                                                                                                             'units, '
                                                                                                                                             'joint '
                                                                                                                                             'seminorms '
                                                                                                                                             'and '
                                                                                                                                             'contact '
                                                                                                                                             'data.'),
                    'b6a91e1520ef1d338db34ef91100a82d0d61d0fd:n1/research/overlap_adjoint_20261205/overlap_joint_covariance_surface_dec27.md': ('f75dc82d506de5a2e8860f9adef30cbbca1de9fe',
                                                                                                                                                1006,
                                                                                                                                                'Surface: '
                                                                                                                                                'fundamental '
                                                                                                                                                'center '
                                                                                                                                                'sign '
                                                                                                                                                'and '
                                                                                                                                                'original '
                                                                                                                                                'SU(2) '
                                                                                                                                                'gauge '
                                                                                                                                                'functional.'),
                    'b6a91e1520ef1d338db34ef91100a82d0d61d0fd:n1/research/overlap_adjoint_20261205/overlap_joint_covariance_joint_dec27.md': ('9fa47ef5e44830ca1cd6a6b248637c0a923896e0',
                                                                                                                                              1006,
                                                                                                                                              'Joint '
                                                                                                                                              '(3),(6): '
                                                                                                                                              'translations, '
                                                                                                                                              'Spin(4), '
                                                                                                                                              'reflection '
                                                                                                                                              'and '
                                                                                                                                              'common '
                                                                                                                                              'source '
                                                                                                                                              'hierarchy.'),
                    'b6a91e1520ef1d338db34ef91100a82d0d61d0fd:n1/research/overlap_adjoint_20261205/overlap_joint_covariance_profiles_dec27.md': ('1982c3ad644e650e1b701e968ecf4503700de1a2',
                                                                                                                                                 1006,
                                                                                                                                                 'Profiles '
                                                                                                                                                 '§1 '
                                                                                                                                                 'and '
                                                                                                                                                 '(4)–(5): '
                                                                                                                                                 'fixed '
                                                                                                                                                 'finite '
                                                                                                                                                 'list '
                                                                                                                                                 'of '
                                                                                                                                                 'joint '
                                                                                                                                                 'smooth '
                                                                                                                                                 'tests '
                                                                                                                                                 'and '
                                                                                                                                                 'complete '
                                                                                                                                                 'shell '
                                                                                                                                                 'sum.'),
                    'b6a91e1520ef1d338db34ef91100a82d0d61d0fd:n1/research/overlap_adjoint_20261205/overlap_joint_covariance_interaction_dec27.md': ('01bf2c4cddad5b79cf0fdea40aee47045217c994',
                                                                                                                                                    1006,
                                                                                                                                                    'Interaction '
                                                                                                                                                    '(6), '
                                                                                                                                                    '§4: '
                                                                                                                                                    'fixed '
                                                                                                                                                    'separated '
                                                                                                                                                    'polynomial '
                                                                                                                                                    'Wick '
                                                                                                                                                    'exclusion '
                                                                                                                                                    'and '
                                                                                                                                                    'positive '
                                                                                                                                                    'margins '
                                                                                                                                                    'through '
                                                                                                                                                    'the '
                                                                                                                                                    'specified '
                                                                                                                                                    'two '
                                                                                                                                                    'limits.')},
         'review': ('754eea2c4b9c14db782458d6327b57c6cce539cb:n1/research/overlap_adjoint_20261205/map132-frozen-review-D11-dec27.md',
                    '03cb359c9a2bcabdfe5a8d4ba39ee3a4689ba58f',
                    1011,
                    6518851251,
                    'Claude Opus 5.6',
                    'Anthropic Claude',
                    'OpenAI GPT-6',
                    'D11 — ACCEPT only after formal paired D05 witness adoption; original #1009 §§3,5,7, exact '
                    'recorder.')},
 'D08': {'proofs': {'b6a91e1520ef1d338db34ef91100a82d0d61d0fd:n1/research/overlap_adjoint_20261205/overlap_joint_covariance_space_dec27.md': ('dcce0ee26b06aea69c6e367e3b429ebc3ff73e83',
                                                                                                                                              1006,
                                                                                                                                              'Space '
                                                                                                                                              '(1),(3)–(5), '
                                                                                                                                              '§4: '
                                                                                                                                              'isometry '
                                                                                                                                              'of '
                                                                                                                                              'complete '
                                                                                                                                              'measured/poly '
                                                                                                                                              'reflected '
                                                                                                                                              'space, '
                                                                                                                                              'Minkowski '
                                                                                                                                              'translations, '
                                                                                                                                              'Lorentz '
                                                                                                                                              'and '
                                                                                                                                              'reconstruction '
                                                                                                                                              'only '
                                                                                                                                              'on '
                                                                                                                                              'four-space.'),
                    'b6a91e1520ef1d338db34ef91100a82d0d61d0fd:n1/research/overlap_adjoint_20261205/overlap_joint_covariance_joint_dec27.md': ('9fa47ef5e44830ca1cd6a6b248637c0a923896e0',
                                                                                                                                              1006,
                                                                                                                                              'Joint '
                                                                                                                                              '(3),(6): '
                                                                                                                                              'covariance '
                                                                                                                                              'and '
                                                                                                                                              'graded '
                                                                                                                                              'reflection '
                                                                                                                                              'on '
                                                                                                                                              'same '
                                                                                                                                              'joint '
                                                                                                                                              'hierarchy.'),
                    'b6a91e1520ef1d338db34ef91100a82d0d61d0fd:n1/research/overlap_adjoint_20261205/overlap_joint_covariance_data_dec27.md': ('efae74d7d14096fb82149bdeb433fd558727ba3b',
                                                                                                                                             1006,
                                                                                                                                             'Data '
                                                                                                                                             '§§3–4: '
                                                                                                                                             'uniform '
                                                                                                                                             'seminorm, '
                                                                                                                                             'local/coincident '
                                                                                                                                             'regularity '
                                                                                                                                             'and '
                                                                                                                                             'graded '
                                                                                                                                             'source '
                                                                                                                                             'conditions '
                                                                                                                                             'on '
                                                                                                                                             'common '
                                                                                                                                             'four-space.'),
                    '754eea2c4b9c14db782458d6327b57c6cce539cb:n1/research/overlap_adjoint_20261205/map132-paired-D05-witness-adoption-dec27.md': ('009244cf2e9a8c814fc7123ed877f5c8fb36cf16',
                                                                                                                                                  1011,
                                                                                                                                                  'Fixed '
                                                                                                                                                  'paired '
                                                                                                                                                  'D05 '
                                                                                                                                                  'witness '
                                                                                                                                                  'and '
                                                                                                                                                  'persistence '
                                                                                                                                                  'used '
                                                                                                                                                  'for '
                                                                                                                                                  'nontriviality, '
                                                                                                                                                  'with '
                                                                                                                                                  'D11 '
                                                                                                                                                  'completed '
                                                                                                                                                  'first.')},
         'review': ('754eea2c4b9c14db782458d6327b57c6cce539cb:n1/research/overlap_adjoint_20261205/map132-frozen-review-D08-dec27.md',
                    '987dbd8d74e43676e5dd64980babf9538a21fa9c',
                    1011,
                    6518851288,
                    'Claude Opus 5.6',
                    'Anthropic Claude',
                    'OpenAI GPT-6',
                    'D08 — ACCEPT only after D06.2 and D11 recorded; original #1009 §§5,7, exact recorder.')}}
AUTH_132_D05 = {'closure_note_append': 'Additional D05 evidence, with no new credit: on the original fitted common physical '
                        'hierarchy the fixed separated two-distance exterior-square Wick exclusion (Interaction '
                        '(6)) and the fixed separated nonzero fourth connected chiral mass-bilinear cumulant '
                        '(review (1), leading free coefficient −1/(12π^8)) together give the paired interaction '
                        'witness. The same literal fixed six field labels and profiles have positive margins '
                        'through the cutoff-first selected-volume limit. This does not transfer the historical '
                        'unit-period surplus-eight margin, which remains recorded and whose volume persistence '
                        'remains unproved; the comparison excludes only the stated single-adjoint Wick family and '
                        'jointly Gaussian law of the six bilinears, not multiple species or mixtures.',
 'evidence': [{'name': 'map132-paired-D05-witness-adoption-dec27.md',
               'sections': 'Additional paired witness, numbered 1 and 2; original historical record preserved.',
               'scope': 'Append-only D05 two fixed separated tests, zero credit.'},
              {'name': 'D11-fixed-Wick-witness-profile-and-generalized-Gaussian-dec27.md',
               'sections': '§§1–6: fixed labels, profiles, selected volume, complex zero set and fourth cumulant.',
               'scope': 'Same fixed D05 physical witness through both limits.'},
              {'name': 'D11-fixed-Wick-cumulant-root-independent-check-dec27.md',
               'sections': 'Independent exact free cumulant check and combined I_J |κ4| test.',
               'scope': 'Finite algebra evidence only, not analytic convergence.'},
              {'name': 'overlap_joint_covariance_cross_family_review_dec27.md',
               'sections': '§3 explicit D05 independent cross-family witness acceptance, §7 clarifications.',
               'scope': 'Original Claude Opus 5.6 decision; no new D05 grade.'}]}
AUTH_132_D05_PINS = {'map132-paired-D05-witness-adoption-dec27.md': ('754eea2c4b9c14db782458d6327b57c6cce539cb:n1/research/overlap_adjoint_20261205/map132-paired-D05-witness-adoption-dec27.md',
                                                 '009244cf2e9a8c814fc7123ed877f5c8fb36cf16',
                                                 1011),
 'D11-fixed-Wick-witness-profile-and-generalized-Gaussian-dec27.md': ('754eea2c4b9c14db782458d6327b57c6cce539cb:n1/research/overlap_adjoint_20261205/D11-fixed-Wick-witness-profile-and-generalized-Gaussian-dec27.md',
                                                                      'b7443e94b88c687b01a02799cfc41acdc322ad31',
                                                                      1011),
 'D11-fixed-Wick-cumulant-root-independent-check-dec27.md': ('754eea2c4b9c14db782458d6327b57c6cce539cb:n1/research/overlap_adjoint_20261205/D11-fixed-Wick-cumulant-root-independent-check-dec27.md',
                                                             'd743d46bdef4f710fd11b6b69177990b22ae9233',
                                                             1011),
 'overlap_joint_covariance_cross_family_review_dec27.md': ('d5d9551898ba169f520b4b77176e5ed1e6153d27:n1/research/overlap_adjoint_20261205/overlap_joint_covariance_cross_family_review_dec27.md',
                                                           '601af491ac46fa0a752646b179ee66fe23832fe3',
                                                           1009)}
HELD_132 = ['D01.2', 'E07.2', 'E08.2', 'E10.2', 'E12.2', 'E13.2', 'E14.2', 'E15.2', 'E16.2']
WEIGHTS_132 = {"D06.2": F(4,5), "D11": F(2), "D08": F(2)}
COMPLETION_132_REASON = 'Cross-family reviewed completion of existing adjoint overlap D06.2, D11 and D08 after zero-credit D05 paired-witness evidence adoption; no criterion, weight, route, or scoring-rule change.'
AUTH_131 = {'D12': {'proofs': {'911e15e7618d82a0f2feb996392779b66af75e72:n1/research/overlap_adjoint_20261205/overlap_d12_cross_family_review_dec26.md': ('d868659401bd5926a53f16614e93ca3e43dc8198',
                                                                                                                                               982,
                                                                                                                                               'Proposition '
                                                                                                                                               '1, '
                                                                                                                                               '§§1–4: '
                                                                                                                                               'supported '
                                                                                                                                               'selection '
                                                                                                                                               'with '
                                                                                                                                               'simultaneous '
                                                                                                                                               'Lusin '
                                                                                                                                               'continuity, '
                                                                                                                                               'all-field '
                                                                                                                                               'boundary '
                                                                                                                                               'and '
                                                                                                                                               'charge '
                                                                                                                                               'transfer, '
                                                                                                                                               'and '
                                                                                                                                               'unchanged '
                                                                                                                                               'D12 '
                                                                                                                                               'criteria.'),
                    '79cb259c89e4fb2b066f55442cf0a778c28eb202:n1/research/overlap_adjoint_20261205/np-D12-supported-selection-adoption-dec27.md': ('f0aa2ce1b04dc6c98b0bd6797a25064e0efc42a5',
                                                                                                                                                   986,
                                                                                                                                                   '§§1–4: '
                                                                                                                                                   'adopt '
                                                                                                                                                   'the '
                                                                                                                                                   'restricted-measure '
                                                                                                                                                   'support, '
                                                                                                                                                   'realizability '
                                                                                                                                                   'by '
                                                                                                                                                   'central-vector '
                                                                                                                                                   'expectations '
                                                                                                                                                   'in '
                                                                                                                                                   'the '
                                                                                                                                                   'original '
                                                                                                                                                   'representation, '
                                                                                                                                                   'and '
                                                                                                                                                   'all '
                                                                                                                                                   'three '
                                                                                                                                                   'D12 '
                                                                                                                                                   'clauses.')},
         'review': ('79cb259c89e4fb2b066f55442cf0a778c28eb202:n1/research/overlap_adjoint_20261205/pr982-D12-proposition1-independent-frozen-ACCEPT-dec27.md',
                    'fb67fd6bbf994af4d837adfd59931ee410a4e2e4',
                    986,
                    6518083036,
                    'OpenAI Dot GPT-6 /root/944_ward_scope',
                    'OpenAI GPT-6',
                    'Anthropic Claude',
                    '§1 Proposition 1 support refinement, §2 pinned inputs, and exact assessment of all three '
                    'unchanged D12 clauses.')},
 'E09': {'proofs': {'351e7368e9bcd37fdf21abc02b3739d74a5c483a:n1/research/overlap_adjoint_20261205/overlap_physical_current_line_dec26.md': ('033ce6d20691f5d7dcf0cb69eda3142b63755f15',
                                                                                                                                             953,
                                                                                                                                             '§§1–5, '
                                                                                                                                             'equations '
                                                                                                                                             '(1)–(8): '
                                                                                                                                             'finite '
                                                                                                                                             'current '
                                                                                                                                             'mixing '
                                                                                                                                             'and '
                                                                                                                                             'line, '
                                                                                                                                             'physical '
                                                                                                                                             'units, '
                                                                                                                                             'common '
                                                                                                                                             'product '
                                                                                                                                             'hierarchy '
                                                                                                                                             'and '
                                                                                                                                             'prescription '
                                                                                                                                             'scope.'),
                    '351e7368e9bcd37fdf21abc02b3739d74a5c483a:n1/research/overlap_adjoint_20261205/overlap_physical_current_normalization_dec26.md': ('fde0603d4a872a79d59330396ea202445539385f',
                                                                                                                                                      953,
                                                                                                                                                      '§§1–5, '
                                                                                                                                                      'equation '
                                                                                                                                                      '(1): '
                                                                                                                                                      'physical '
                                                                                                                                                      'normalized '
                                                                                                                                                      'opposite '
                                                                                                                                                      'flux '
                                                                                                                                                      'transformation '
                                                                                                                                                      'with '
                                                                                                                                                      'arbitrary '
                                                                                                                                                      'distant '
                                                                                                                                                      'spectators; '
                                                                                                                                                      'exact '
                                                                                                                                                      'coefficient '
                                                                                                                                                      'and '
                                                                                                                                                      'common '
                                                                                                                                                      'modulus.'),
                    '351e7368e9bcd37fdf21abc02b3739d74a5c483a:n1/research/overlap_adjoint_20261205/overlap_physical_current_local_dec26.md': ('1d8c0631f1ffcc0b3ae1151fd5bdd09ea1fc20d1',
                                                                                                                                              953,
                                                                                                                                              '§§1–5, '
                                                                                                                                              'equation '
                                                                                                                                              '(12): '
                                                                                                                                              'actual '
                                                                                                                                              'localized '
                                                                                                                                              'flux '
                                                                                                                                              'extraction '
                                                                                                                                              'and '
                                                                                                                                              'spectator-independent '
                                                                                                                                              'estimate '
                                                                                                                                              'at '
                                                                                                                                              'fixed '
                                                                                                                                              'period.')},
         'review': ('09f2e712560375c334f2c069fe29ae34aba2958c:n1/research/overlap_adjoint_20261205/map131-frozen-review-E09-dec27.md',
                    'fc4708c72732cbf24ac3b5c109362569c6bb782a',
                    989,
                    6518088097,
                    'Claude Opus 5.6',
                    'Anthropic Claude',
                    'OpenAI GPT-6',
                    '§1 exact source and hypotheses, §2 verbatim original #987 §5 E09 ACCEPT, §3 root-recorder '
                    'scope; §4 A/B qualifications do not change this verdict.')},
 'E11': {'proofs': {'351e7368e9bcd37fdf21abc02b3739d74a5c483a:n1/research/overlap_adjoint_20261205/overlap_physical_current_deletions_dec26.md': ('edab90a8a9682744de1942fb76ac6a3278f9a0cc',
                                                                                                                                                  953,
                                                                                                                                                  'Proposition '
                                                                                                                                                  'and '
                                                                                                                                                  '§§1–4: '
                                                                                                                                                  'separated '
                                                                                                                                                  'equations '
                                                                                                                                                  'in '
                                                                                                                                                  'the '
                                                                                                                                                  'full '
                                                                                                                                                  'physical '
                                                                                                                                                  'polynomial '
                                                                                                                                                  'and '
                                                                                                                                                  'auxiliary '
                                                                                                                                                  'list, '
                                                                                                                                                  'exact '
                                                                                                                                                  'deletion '
                                                                                                                                                  'and '
                                                                                                                                                  'their '
                                                                                                                                                  'sums.'),
                    '351e7368e9bcd37fdf21abc02b3739d74a5c483a:n1/research/overlap_adjoint_20261205/overlap_physical_current_breaking_dec26.md': ('477bdb1d3696b666bd5bb1da8248c4c04b4c15c4',
                                                                                                                                                 953,
                                                                                                                                                 '§§3–5, '
                                                                                                                                                 'equations '
                                                                                                                                                 '(9)–(10): '
                                                                                                                                                 'direct '
                                                                                                                                                 'opposite-charge '
                                                                                                                                                 'bound '
                                                                                                                                                 'and '
                                                                                                                                                 'physical '
                                                                                                                                                 'normalized '
                                                                                                                                                 'conservation '
                                                                                                                                                 'at '
                                                                                                                                                 'each '
                                                                                                                                                 'period '
                                                                                                                                                 'and '
                                                                                                                                                 'on '
                                                                                                                                                 'four-space.'),
                    '351e7368e9bcd37fdf21abc02b3739d74a5c483a:n1/research/overlap_adjoint_20261205/overlap_physical_current_line_dec26.md': ('033ce6d20691f5d7dcf0cb69eda3142b63755f15',
                                                                                                                                             953,
                                                                                                                                             '§4, '
                                                                                                                                             'equation '
                                                                                                                                             '(8): '
                                                                                                                                             'conserved '
                                                                                                                                             'physical '
                                                                                                                                             'current '
                                                                                                                                             'combination '
                                                                                                                                             'against '
                                                                                                                                             'all '
                                                                                                                                             'products '
                                                                                                                                             'of '
                                                                                                                                             'the '
                                                                                                                                             'common '
                                                                                                                                             'hierarchy.')},
         'review': ('09f2e712560375c334f2c069fe29ae34aba2958c:n1/research/overlap_adjoint_20261205/map131-frozen-review-E11-dec27.md',
                    'a908627008915bad0e5ce044be45c588c8e0b455',
                    989,
                    6518088177,
                    'Claude Opus 5.6',
                    'Anthropic Claude',
                    'OpenAI GPT-6',
                    '§1 exact source and hypotheses, §2 verbatim original #987 §5 E11 ACCEPT, §3 root-recorder '
                    'scope; §4 A/B qualifications do not change this verdict.')},
 'F06': {'proofs': {'82a2a324620a07644bac5a6f891b27beed164607:n1/research/overlap_adjoint_20261205/overlap_full_action_ward_dec26.md': ('607f2d52319db1f4cb2e03dc23d88e2f89852852',
                                                                                                                                        981,
                                                                                                                                        '§§1–4, '
                                                                                                                                        'equations '
                                                                                                                                        '(1)–(5): '
                                                                                                                                        'exact '
                                                                                                                                        'charge '
                                                                                                                                        'derivations '
                                                                                                                                        'and '
                                                                                                                                        'product '
                                                                                                                                        'Ward '
                                                                                                                                        'brackets '
                                                                                                                                        'on '
                                                                                                                                        'completed '
                                                                                                                                        'local '
                                                                                                                                        'products.'),
                    '82a2a324620a07644bac5a6f891b27beed164607:n1/research/overlap_adjoint_20261205/overlap_full_action_cone_dec26.md': ('bcb145815c642316efb7af87b585df84a3adaf51',
                                                                                                                                        981,
                                                                                                                                        '§§1,3,4, '
                                                                                                                                        'equation '
                                                                                                                                        '(6): '
                                                                                                                                        'positive-form '
                                                                                                                                        'descent, '
                                                                                                                                        'graph '
                                                                                                                                        'product '
                                                                                                                                        'and '
                                                                                                                                        'Euclidean '
                                                                                                                                        'charge '
                                                                                                                                        'insertion '
                                                                                                                                        'commutator.'),
                    '82a2a324620a07644bac5a6f891b27beed164607:n1/research/overlap_adjoint_20261205/overlap_full_action_fields_dec26.md': ('ba569a56e10b303433ddcf7913b4a5b994c8d2b9',
                                                                                                                                          981,
                                                                                                                                          'Theorem '
                                                                                                                                          'and '
                                                                                                                                          '§§1–4, '
                                                                                                                                          'equation '
                                                                                                                                          '(1): '
                                                                                                                                          'unique '
                                                                                                                                          'local '
                                                                                                                                          'odd '
                                                                                                                                          'action '
                                                                                                                                          'of '
                                                                                                                                          'either '
                                                                                                                                          'chirality '
                                                                                                                                          'in '
                                                                                                                                          'every '
                                                                                                                                          'finite '
                                                                                                                                          'field '
                                                                                                                                          'dimension.')},
         'review': ('09f2e712560375c334f2c069fe29ae34aba2958c:n1/research/overlap_adjoint_20261205/map131-frozen-review-F06-dec27.md',
                    '7d8ea69a3ae1ea86503ec73d8131f2ab35652e82',
                    989,
                    6518088230,
                    'Claude Opus 5.6',
                    'Anthropic Claude',
                    'OpenAI GPT-6',
                    '§1 exact source and hypotheses, §2 verbatim original #987 §5 F06 ACCEPT, §3 root-recorder '
                    'scope; §4 A/B qualifications do not change this verdict.')}}
HELD_131 = [x for x in HELD_130 if x not in {"D12", "E09", "E11", "F06"}]
WEIGHTS_131 = {atom: F(1) for atom in ("D12", "E09", "E11", "F06")}
COMPLETION_131_REASON = ("Cross-family reviewed completion of existing adjoint overlap D12, E09, E11 and F06; "
                         "no criterion, weight, route, or scoring-rule change.")
COMPLETION_130_REASON = ("Cross-family reviewed completion of the four existing adjoint overlap local hierarchy and "
                         "physical operator obligations; no criterion, weight, route, or scoring-rule change.")
COMPLETION_124_REASON = ("Cross-family reviewed completion of existing adjoint overlap F10; "
                         "no criterion, weight, route, or scoring-rule change.")
MIXED_128_REASON = ("Cross-family reviewed partial grade on D03.2.2 and completion of existing adjoint overlap "
                    "D04.2, D07.2 and D10.2; no criterion, weight, route, or scoring-rule change.")
SCHEDULE_128 = {
    "bands": "74bd292239c35addb62e0774ca61a0914f78a452",
    "stationary": "2aed01970a66f66d323d33ed362d1e66aabe5280",
    "step": "6733e4b85872a5f19ef58c725d7b51242c4d2bd8",
    "tangent": "ffd0ec4dda00d0dd630947703869f086a53e975a",
    "ratio": "da2614105c391e79be4e5a213805338f0ff91923",
    "common": "c07cdcd69795530093b3566ba10ce8640ca61923",
    "columns": "0af3494e8e99bbc22130965f8848da43fbe0af50",
    "products": "6e9b4c707fe61b3e652d119cd70eb058fc749b41",
    "derivatives": "fbdcb76d2c635202ced943ba9b9ca62f88abf29e",
    "limits": "6cb1cb6755310124994ad9b99596bf95b2c66336",
    "translations": "5f988c639db34254db83b538ce41e709b3d2a66e",
    "reflection": "beb174559c379ad9e4ffc9b8e89671e49aeee1ba",
}
JOINT_128 = {
    "table": "e740066ac9bbe1c41b68ec70286c9397fefc5486",
    "passage": "38643b7d3b4d7afff33f193983795526fad3569c",
    "local": "b2fa9955f2a05b98345fa2e6112b989148dfae21",
    "ordinary": "661f48fbbcb25b807c71b6268f17e5e6370aefa1",
    "contacts": "24bc7c181e95df09246f538a18e4f703027665f6",
    "variation": "12bdbf486f0432f8c14c37b4f4e2107536bf0b27",
    "sewing": "599d8226d8e7f5990d673531c3631825515b9c8b",
    "limits": "61cffc261002b5877ff8a6035100c614e8fbff8b",
    "volume": "48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2",
    "halves": "9488b30ffc1686bfc4ad72498be5cf0289237307",
    "offsets": "bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b",
}
MIXED_128_PROOFS = {
    "D03.2.2": (tuple(k for k in SCHEDULE_128 if k != "reflection"), ()),
    "D04.2": (("products", "translations"), ("table","passage","local","ordinary","contacts","variation","sewing","limits")),
    "D07.2": (("reflection",), ("halves","offsets","limits","contacts","sewing")),
    "D10.2": (("common","limits","translations"), ("volume","limits","sewing")),
}
ACTIVE_ROUTES = ("wilson_majorana", "adjoint_overlap")
PLAN_PREFIX = "n1/milestones/grade_transitions/"
# The first generic step is anchored to the actually published map, not any
# user-provided predecessor that happens to have the same version string.
BASELINE_113 = {
    "n1/milestones/ledger.json": "2bdbc78f6950f589ac2075776b2a417f21aea216",
    "n1/milestones/assessment.json": "bde8b1d9342d42a749cdd7020c311d90746b675b",
    "coordination/project.json": "80af01ff9f83c20b6128cb32a6ea070207f5ea31",
}
CANONICAL = frozenset(("README.md", "assessment.json", "catalog.md", "ledger.json",
                       "obstructions.md", "revisions.md", "scope_audit.md", "workflow.md"))


def transition_version(version):
    m = re.fullmatch(r"1\.([1-9][0-9]*)\.0", version) if isinstance(version, str) else None
    return bool(m and int(m.group(1)) >= 14)


def stem(version):
    if not transition_version(version):
        raise ValueError("unsupported incremental grade map")
    return "map_" + version.replace(".", "_")


def plan_path(version):
    return PLAN_PREFIX + stem(version) + ".json"


def pin_path(version):
    return "coordination/grade_transition_assessment_pin_" + version.rsplit(".", 1)[0].replace(".", "_") + ".json"


def archive_path(plan, original):
    base = "n1/milestones/history/map_" + plan["predecessor"].replace(".", "_")
    if original.startswith("n1/milestones/") and original.removeprefix("n1/milestones/") in CANONICAL:
        tail = original.removeprefix("n1/milestones/")
    elif original == "coordination/project.json":
        tail = "project.json"
    elif original == "coordination/assessment.json":
        tail = "coordination_assessment.json"
    elif original == "COORDINATION.md":
        tail = original
    else:
        tail = "programs/" + original
    return base + "/" + tail


def rational(value):
    value = F(value)
    return {"numerator": value.numerator, "denominator": value.denominator}


def strict_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate grade plan JSON field: " + key)
        result[key] = value
    return result


def model_family(value):
    """Independent provider-family identity, not the model/version label."""
    if not isinstance(value, str) or not value.strip():
        raise ValueError("empty grade review model family")
    tokens = set(re.findall(r"[a-z]+", value.casefold()))
    groups = {
        "openai": {"openai", "gpt", "codex", "astra"},
        "anthropic": {"anthropic", "claude", "opus", "sonnet"},
        "google": {"google", "gemini", "antigravity"},
    }
    recognized = [name for name, family in groups.items() if tokens & family]
    if len(recognized) != 1:
        raise ValueError("unrecognized or ambiguous grade review model family")
    return recognized[0]


def authorize_136(root, require, blob, raw, descriptor):
    """Independent copy of the Map 1.36 authorization: pinned plan plus archived signed comment."""
    rows = descriptor['decisions']
    require(blob(raw) == AUTH_136['plan_blob'] and len(rows) == 1
            and tuple(rows[0][k] for k in ('route', 'atom', 'weight', 'prior_grade', 'grade', 'status')) == AUTH_136['row']
            and (rows[0]['reviewer_family'], rows[0]['author_family']) == AUTH_136['families']
            and (rows[0]['review'], *(descriptor['sources'][rows[0]['review']][k] for k in ('blob_sha', 'pull_request')))
            == AUTH_136['scope']
            and all(rows[0]['review_receipt'].get(k) == v for k, v in AUTH_136['receipt'].items())
            and descriptor['refused'] == AUTH_136['refused'],
            'Map 1.36 exact cross-family D01.2 issue-comment authorization or held frontier changed')
    rr = rows[0]['review_receipt']
    data = (root / rr['comment_record_path']).read_bytes()
    item = json.loads(data)
    require(blob(data) == rr['comment_record_blob']
            and hashlib.sha256(item['body'].encode()).hexdigest() == rr['body_sha256']
            and (item['id'], item['html_url'], item['user']['id'], item['user']['login'],
                 item['created_at'], item['updated_at'])
            == tuple(rr[k] for k in ('id', 'url', 'author_id', 'author_login', 'created_at', 'updated_at')),
            'Map 1.36 exact external comment record changed')


def validate_transition(api, assessment, route_ids, project, *, candidate=False, published=False):
    root = api["ROOT"]
    require, same, blob = api["require"], api["grade_same"], api["git_blob_sha"]
    exact = api["grade_json_bytes"]
    version = assessment["map_version"]
    if version == "1.34.0":
        require(AUTH_134 is not None, "Map 1.34 scientific authorization is pending")
    if version == "1.33.0":
        require(AUTH_133 is not None, "Map 1.33 scientific authorization is pending")
    if version == "1.32.0":
        require(AUTH_132 is not None and AUTH_132_D05 is not None and AUTH_132_D05_PINS is not None, "Map 1.32 scientific authorization is pending")
    if version == "1.31.0":
        require(AUTH_131 is not None, "Map 1.31 scientific authorization is pending")
    if version == "1.30.0":
        require(AUTH_130 is not None, "Map 1.30 scientific authorization is pending")
    raw_plan = (root / plan_path(version)).read_bytes()
    plan = json.loads(raw_plan, parse_float=F, object_pairs_hook=strict_object)
    require(set(plan) == {"version", "predecessor", "date", "timezone", "human_operator",
            "implementation_author", "implementation_authors", "source_main", "archive",
            "sources", "decisions", "refused", "reviewed_paths"} | ({"d05_adoption"} if version == "1.32.0" else set()),
            "incremental grade plan schema changed")
    require(plan["version"] == version and
            plan["predecessor"] == "1." + str(int(version.split(".")[1])-1) + ".0",
            "incremental grade predecessor is not the immediately prior version")
    completion = version in {"1.20.0", "1.21.0", "1.22.0", "1.24.0", "1.29.0", "1.30.0", "1.31.0", "1.32.0", "1.33.0", "1.34.0", "1.37.0", "1.38.0", "1.39.0", "1.40.0"}
    completion140 = version == "1.40.0"
    completion139 = version == "1.39.0"
    completion138 = version == "1.38.0"
    completion137 = version == "1.37.0"
    completion134 = version == "1.34.0"
    mixed135 = version == "1.35.0"
    partial136 = version == "1.36.0"
    if partial136:
        authorize_136(root, require, blob, raw_plan, plan)
    if completion140:
        require(blob(raw_plan) == 'e8076ba0d9953ca94af436b21a0fdb05b5965bbe', 'Map 1.40 exact cross-family signed plan changed')
        for row in plan['decisions']:
            rr = row['review_receipt']; data = (root / rr['comment_record_path']).read_bytes(); item = json.loads(data)
            require(blob(data) == rr['comment_record_blob'] and __import__('hashlib').sha256(item['body'].encode()).hexdigest() == rr['body_sha256']
                and (item['id'], item['html_url'], item['user']['id'], item['user']['login'], item['created_at'], item['updated_at']) == tuple(rr[k] for k in ('id', 'url', 'author_id', 'author_login', 'created_at', 'updated_at')), 'Map 1.40 exact signed comment changed')
    if completion139:
        require(blob(raw_plan) == '44cadc7b517a67faa0d93b3dfac19401a7c44114', 'Map 1.39 exact cross-family signed plan changed')
        for row in plan['decisions']:
            rr = row['review_receipt']; data = (root / rr['comment_record_path']).read_bytes(); item = json.loads(data)
            require(blob(data) == rr['comment_record_blob'] and __import__('hashlib').sha256(item['body'].encode()).hexdigest() == rr['body_sha256']
                and (item['id'], item['html_url'], item['user']['id'], item['user']['login'], item['created_at'], item['updated_at']) == tuple(rr[k] for k in ('id', 'url', 'author_id', 'author_login', 'created_at', 'updated_at')), 'Map 1.39 exact signed comment changed')
    if completion138:
        require(blob(raw_plan) == '28479860f750e1051a61dade9614b1a6639c5e5b', 'Map 1.38 exact cross-family signed plan changed')
        for row in plan['decisions']:
            rr = row['review_receipt']; data = (root / rr['comment_record_path']).read_bytes(); item = json.loads(data)
            require(blob(data) == rr['comment_record_blob'] and __import__('hashlib').sha256(item['body'].encode()).hexdigest() == rr['body_sha256']
                and (item['id'], item['html_url'], item['user']['id'], item['user']['login'], item['created_at'], item['updated_at']) == tuple(rr[k] for k in ('id', 'url', 'author_id', 'author_login', 'created_at', 'updated_at')), 'Map 1.38 exact signed comment changed')
    if completion137:
        require(blob(raw_plan) == 'e668e90d5049216f7c26706daba9fb25c5b36b46', 'Map 1.37 exact cross-family signed plan changed')
        for row in plan['decisions']:
            rr = row['review_receipt']; data = (root / rr['comment_record_path']).read_bytes(); item = json.loads(data)
            require(blob(data) == rr['comment_record_blob'] and __import__('hashlib').sha256(item['body'].encode()).hexdigest() == rr['body_sha256']
                and (item['id'], item['html_url'], item['user']['id'], item['user']['login'], item['created_at'], item['updated_at']) == tuple(rr[k] for k in ('id', 'url', 'author_id', 'author_login', 'created_at', 'updated_at')), 'Map 1.37 exact signed comment changed')
    if mixed135:
        require(plan["sources"] == AUTH_135["sources"] and plan["decisions"] == AUTH_135["rows"]
                and plan["source_main"] == AUTH_135["source_main"] and plan["refused"] == AUTH_135["refused"],
                "Map 1.35 exact cross-family E13.2 issue-comment authorization or held frontier changed")
        for row in AUTH_135["rows"]:
            rr=row["review_receipt"]
            data=(root/rr["comment_record_path"]).read_bytes()
            item=json.loads(data)
            require(blob(data)==rr["comment_record_blob"] and item["id"]==rr["id"] and item["html_url"]==rr["url"] and item["user"]["id"]==rr["author_id"] and item["user"]["login"]==rr["author_login"] and item["created_at"]==rr["created_at"] and item["updated_at"]==rr["updated_at"] and __import__("hashlib").sha256(item["body"].encode()).hexdigest()==rr["body_sha256"], "Map 1.35 exact external comment record changed")
    if completion134:
        require(plan["sources"] == AUTH_134["sources"] and plan["decisions"] == [AUTH_134["row"]]
                and plan["source_main"] == AUTH_134["source_main"] and plan["refused"] == HELD_134,
                "Map 1.34 exact cross-family E13.2 issue-comment authorization or held frontier changed")
        rr=AUTH_134["row"]["review_receipt"]
        data=(root/rr["comment_record_path"]).read_bytes()
        item=json.loads(data)
        require(blob(data)==rr["comment_record_blob"] and item["id"]==rr["id"] and item["html_url"]==rr["url"] and item["user"]["id"]==rr["author_id"] and item["user"]["login"]==rr["author_login"] and item["created_at"]==rr["created_at"] and item["updated_at"]==rr["updated_at"] and __import__("hashlib").sha256(item["body"].encode()).hexdigest()==rr["body_sha256"], "Map 1.34 exact external comment record changed")
    completion133 = version == "1.33.0"
    if completion133:
        require(plan["sources"] == AUTH_133["sources"] and plan["decisions"] == [AUTH_133["row"]]
                and plan["source_main"] == AUTH_133["source_main"] and plan["refused"] == HELD_133,
                "Map 1.33 exact cross-family E14.2 signed PR authorization or held frontier changed")
    completion132 = version == "1.32.0"
    if completion132:
        require(set(AUTH_132) == set(WEIGHTS_132)
                and [(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]] == [(a, "adjoint_overlap", w) for a,w in WEIGHTS_132.items()]
                and plan["refused"] == HELD_132 and plan["d05_adoption"] == AUTH_132_D05, "Map 1.32 exact authorization or D05 adoption changed")
    completion131 = version == "1.31.0"
    if completion131:
        require(set(AUTH_131) == set(WEIGHTS_131)
                and [(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [(a, "adjoint_overlap", w) for a,w in WEIGHTS_131.items()]
                and plan["refused"] == HELD_131, "Map 1.31 exact frontier changed")
    completion130 = version == "1.30.0"
    if completion130:
        require(set(AUTH_130) == set(WEIGHTS_130) and
                [(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [(a, "adjoint_overlap", w) for a,w in WEIGHTS_130.items()]
                and plan["refused"] == HELD_130, "Map 1.30 exact frontier changed")
    completion129 = version == "1.29.0"
    if completion129:
        require([(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [("F09", "adjoint_overlap", F(2))] and plan["refused"] == F09_129_HELD,
                "1.29 authorizes only F09 completion and the exact held set")
    completion121 = version == "1.21.0"
    completion122 = version == "1.22.0"
    partial123 = version == "1.23.0"
    partial125 = version == "1.25.0"
    partial126 = version == "1.26.0"
    partial127 = version == "1.27.0"
    mixed128 = version == "1.28.0"
    if mixed128:
        require([(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [("D03.2.2", "adjoint_overlap", F(6,5)), ("D04.2", "adjoint_overlap", F(4,5)),
                    ("D07.2", "adjoint_overlap", F(4,5)), ("D10.2", "adjoint_overlap", F(8,5))]
                and sorted(plan["refused"]) == ["D11","E07.2","E11","E12.2","E13.2","E14.2","E15.2","E16.2"],
                "1.28 authorizes only the exact four ordered adjoint-overlap decisions and held set")
    if partial127:
        require([(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [("E15.2", "adjoint_overlap", F(4,5))]
                and sorted(plan["refused"]) == ["D11", "E07.2", "E12.2", "E13.2", "E16.2"],
                "1.27 authorizes only E15.2 partial reassessment and the exact held set")
    if partial126:
        require([(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [("E08.2", "adjoint_overlap", F(8,5))],
                "1.26 authorizes only E08.2 partial reassessment")
    if partial125:
        require([(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [("E10.2", "adjoint_overlap", F(4,5))],
                "1.25 authorizes only E10.2 partial reassessment")
    completion124 = version == "1.24.0"
    if completion124:
        require([(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [("F10", "adjoint_overlap", F(2))],
                "1.24 authorizes only F10 completion")
    if partial123:
        require([(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [("E13.2", "adjoint_overlap", F(8,5))],
                "1.23 authorizes only E13.2 partial reassessment")
    if version == "1.20.0":
        require(len(plan["decisions"]) == 1 and plan["decisions"][0]["atom"] == "F02"
                and plan["decisions"][0]["route"] == "adjoint_overlap",
                "1.20 authorized completion singleton changed")
    if completion121:
        require([(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [("F04", "adjoint_overlap", F(1)), ("F08", "adjoint_overlap", F(2))],
                "1.21 ordered F04/F08 completion decision set changed")
    if completion122:
        require([(d["atom"], d["route"], F(d["weight"])) for d in plan["decisions"]]
                == [("F03", "adjoint_overlap", F(1)), ("F07", "adjoint_overlap", F(1))],
                "1.22 ordered F03/F07 completion decision set changed")
    completion_weights = (WEIGHTS_134 if completion134 else WEIGHTS_133 if completion133 else WEIGHTS_132 if completion132 else WEIGHTS_131 if completion131 else WEIGHTS_130 if completion130 else {"F09": F(2)} if completion129 else
                          {"F10": F(2)} if completion124 else
                          {"F03": F(1), "F07": F(1)} if completion122 else
                          {"F04": F(1), "F08": F(2)} if completion121 else {"F02": F(2)})
    if mixed128:
        completion_weights = {"D04.2": F(4,5), "D07.2": F(4,5), "D10.2": F(8,5)}
    if completion140: completion_weights = {"D01.2": F(8,5)}
    if completion139: completion_weights = {"E07.2": F(9,5)}
    if completion138: completion_weights = {"E12.2": F(8,5)}
    if completion137: completion_weights = {"E08.2": F(8,5), "E10.2": F(4,5)}
    if mixed135: completion_weights = {"E15.2": F(4,5), "E16.2": F(4,5)}
    completed_count = 2 if mixed135 or completion137 else 4 if completion130 or completion131 else 3 if mixed128 or completion132 else 2 if completion121 or completion122 else 1
    if version == "1.14.0":
        require(all(plan["archive"].get(p) == h for p, h in BASELINE_113.items()),
                "incremental grade anchor differs from published 1.13")
        require([d["atom"] for d in plan["decisions"]] == ["E14.2"]
                and sorted(plan["refused"]) == ["D06.2", "E12.2", "E13.2", "E15.2"],
                "1.14 authorized grade decision set changed")

    pins = runpy.run_path(str(root / "n1/milestones/grade_transition_pin.py"))
    pins["verify_sources"](plan, root=root)

    def archived(original):
        data = (root / archive_path(plan, original)).read_bytes()
        require(blob(data) == plan["archive"][original], "altered archived input " + original)
        return data

    before = json.loads(archived("n1/milestones/ledger.json"), parse_float=F)
    old_bytes = archived("n1/milestones/assessment.json")
    old = json.loads(old_bytes, parse_float=F)
    old_project = json.loads(archived("coordination/project.json"), parse_float=F)
    require(before["map_version"] == old["map_version"] == plan["predecessor"]
            and old["assessment_state"] == "reviewed"
            and same(old["scoring_revision"], before["scoring_revision"])
            and old["scoring_rule"] == "graded_v1"
            and set(old["route_scores"]) == route_ids,
            "incremental grade predecessor not canonical reviewed same-route assessment")
    # Authenticate the old published assessment pin, not only its archive hash.
    old_source = old_project["milestone_source"]
    require(not old_source.get("pending_pins") and old_source["assessment_path"] == "n1/milestones/assessment.json"
            and old_source["assessment_blob"] == blob(old_bytes)
            and old_source["assessed_main"] == before["assessed_main"],
            "incremental predecessor lacks final coordination pin")
    old_pin = ("coordination/overlap_partial_grade_assessment_pin_1_13.json"
               if plan["predecessor"] == "1.13.0" else pin_path(plan["predecessor"]))
    old_verifier = runpy.run_path(str(root / "n1/milestones/published_pin.py"))["verify"]
    old_verifier(json.loads((root / old_pin).read_bytes()), old_source["commit"],
                 old_source["assessment_path"], old_source["assessment_blob"], old_bytes)

    live = json.loads((root / "n1/milestones/ledger.json").read_bytes(), parse_float=F)
    status = "pending" if candidate else "accepted"
    require(assessment["assessment_state"] == ("proposed" if candidate else "reviewed"),
            "pending or reviewed transition must use the appropriate check mode")
    require(not (candidate and published), "candidate cannot be a published transition")
    require(same(live["scoring_revision"], assessment["scoring_revision"]),
            "incremental grade ledger revision disagrees with assessment")
    main = plan["source_main"]
    expected_ledger = copy.deepcopy(before)
    expected_ledger.update(map_version=version, assessment_date=plan["date"],
                           assessment_timezone=plan["timezone"], assessed_main=main["commit"],
                           assessed_main_tree=main["tree"])
    expected_ledger["scoring_revision_history"].append(copy.deepcopy(before["scoring_revision"]))
    registered = {s["id"]: s for s in before["evidence"]}
    ids = {}
    for name, source in plan["sources"].items():
        require(set(source) == {"id", "path", "commit", "blob_sha", "kind", "pull_request", "availability", "url"},
                "unexpected incremental grade source fields")
        identity = source["id"]
        require(identity == source["commit"] + ":" + source["path"]
                and Path(source["path"]).name == name and source["availability"] == "assessed_main"
                and blob((root / source["path"]).read_bytes()) == source["blob_sha"],
                "invalid incremental grade source metadata or bytes")
        if identity in registered:
            require(same(source, registered[identity]), "incremental grade source changed existing record")
        else:
            require(not any(s["path"] == source["path"] and s["blob_sha"] == source["blob_sha"]
                            and s["availability"] == "assessed_main" for s in registered.values()),
                    "duplicate incremental grade source bytes")
            expected_ledger["evidence"].append(copy.deepcopy(source))
            registered[identity] = source
            if source["commit"] not in expected_ledger["main_evidence_commits"]:
                expected_ledger["main_evidence_commits"].append(source["commit"])
        ids[name] = identity

    leaves = api["grade_leaves"](expected_ledger)
    prior = api["grade_totals"](before)
    rows = []
    seen = set()
    refused = plan["refused"]
    require(isinstance(refused, list) and len(set(refused)) == len(refused)
            and all(x in leaves for x in refused), "invalid held-grade set")
    if partial127:
        for atom in ("D11", "E07.2", "E12.2", "E13.2", "E16.2"):
            held = leaves[atom][0]["routes"]["adjoint_overlap"]
            require(held["status"] == "partial"
                    and F(held.get("grade", "1/2"))
                        == (F(1,2) if atom in {"D11", "E07.2"} else F(3,4)),
                    "1.27 incorrect held predecessor grade " + atom)
    if mixed128:
        for atom in plan["refused"]:
            held = leaves[atom][0]["routes"]["adjoint_overlap"]
            require(held["status"] == "partial"
                    and F(held.get("grade", "1/2")) == (F(1,2) if atom in {"D11", "E07.2"} else F(3,4)),
                    "1.28 incorrect held predecessor status or grade " + atom)
    gains = {r: F(0) for r in route_ids}
    completion_gains = {r: F(0) for r in route_ids}
    used = set()
    if completion132:
        adoption = plan["d05_adoption"]
        require(set(adoption) == {"closure_note_append","evidence"} and isinstance(adoption["closure_note_append"],str) and adoption["closure_note_append"].strip() and adoption["evidence"], "invalid D05 adoption")
        d05 = leaves["D05"][0]["routes"]["adjoint_overlap"]
        require(d05["status"] == "complete" and d05["closure_note"], "D05 must already be complete")
        for ref in adoption["evidence"]:
            require(set(ref) == {"name","sections","scope"} and all(isinstance(ref[x],str) and ref[x].strip() for x in ("sections","scope")), "invalid D05 evidence")
            sid = ids[ref["name"]]
            require((sid,registered[sid]["blob_sha"],registered[sid]["pull_request"]) == AUTH_132_D05_PINS[ref["name"]], "D05 evidence exact pin changed")
            require(registered[sid]["kind"] in {"proof_note","scope_review"} and all(x["source"] != sid for x in d05["closure_evidence"]), "D05 adoption must append new-to-D05 source")
            d05["closure_evidence"].append(dict(source=sid,sections=ref["sections"],scope=ref["scope"]))
            used.add(ref["name"])
        d05["closure_note"] += " " + adoption["closure_note_append"]

    completion_scope_ids, completion_receipt_ids = set(), set()
    require(isinstance(plan["decisions"], list) and plan["decisions"], "empty incremental grade decisions")
    for row in plan["decisions"]:
        decision_fields = {"atom", "route", "weight", "prior_grade", "grade", "status", "grade_basis",
                           "review", "reviewer", "reviewer_family", "author_family", "review_sections",
                           "review_receipt", "proofs", "proof_sections"}
        row_completion = completion or ((mixed128 or mixed135) and row["atom"] in completion_weights)
        if row_completion:
            decision_fields |= {"hypothesis_checks", "excluded_claims", "next_action"}
        require(set(row) == decision_fields, "unexpected incremental grade decision fields")
        atom, route = row["atom"], row["route"]
        key = atom, route
        require(key not in seen and atom not in refused and route in ACTIVE_ROUTES,
                "duplicate, held or inactive incremental grade decision")
        seen.add(key)
        leaf, weight = leaves[atom]
        st = leaf["routes"][route]
        if row_completion:
            require(atom in completion_weights and route == "adjoint_overlap"
                    and weight == F(row["weight"]) == completion_weights[atom]
                    and st["status"] == "partial" and row["status"] == "complete"
                    and F(row["prior_grade"]) == F(st.get("grade","1/2")) == (F(1,2) if completion132 and atom == "D11" else F(3,4))
                    and F(row["grade"]) == 1
                    and ((not any(k in st for k in ("grade","grade_basis","grade_review"))) if completion132 and atom == "D11" else (all(k in st for k in ("grade","grade_basis","grade_review")) and st["grade_review"]["evidence"]))
                    and "completion_status_review" not in st,
                    version + " must complete only the authorized original 3/4 state")
            require(all(isinstance(row[k], list) and row[k]
                        and all(isinstance(x, str) and x.strip() for x in row[k])
                        for k in ("hypothesis_checks", "excluded_claims"))
                    and isinstance(row["next_action"], str) and row["next_action"].strip(),
                    version + " completion missing exact scoped hypotheses, exclusions or next action")
        else:
            require(weight == F(row["weight"]) and row["status"] == st["status"] == "partial"
                    and F(row["prior_grade"]) == F(1,2) and F(row["grade"]) == F(3,4)
                    and not any(k in st for k in ("grade", "grade_basis", "grade_review")),
                    "incremental grade may not alter weights or status: " + atom)
        require(st["closure_evidence"] and all(registered[x["source"]]["availability"] == "assessed_main"
                                              for x in st["closure_evidence"]),
                "incremental grade requires existing main-available partial evidence")
        require(isinstance(row["reviewer"], str) and row["reviewer"].strip()
                and isinstance(row["grade_basis"], str) and row["grade_basis"].strip()
                and model_family(row["reviewer"]) == model_family(row["reviewer_family"])
                and model_family(row["reviewer_family"]) != model_family(row["author_family"])
                and plan["sources"][row["review"]]["kind"] == "scope_review"
                and row["review_receipt"]["commit"] == plan["sources"][row["review"]]["commit"]
                and row["proofs"] and len(row["proofs"]) == len(set(row["proofs"]))
                and set(row["proof_sections"]) == set(row["proofs"])
                and all(plan["sources"][p]["kind"] == "proof_note" for p in row["proofs"]),
                "incremental grade lacks cross-family scope or proof evidence: " + atom)
        if completion or partial123 or partial125 or partial126 or partial127 or mixed128 or mixed135 or partial136:
            frozen_ids = {x["id"] for x in before["evidence"]}
            receipt = row["review_receipt"]
            scope_source = plan["sources"][row["review"]]
            if completion140:
                require(ids[row['review']] not in frozen_ids and receipt['kind'] == 'signed_issue_comment'
                    and receipt['commit'] == scope_source['commit']
                    and receipt['url'] == ('https://github.com/' + before['repository'] + '/pull/' + str(scope_source['pull_request']) + '#issuecomment-' + str(receipt['id'])), 'Map 1.40 exact signed receipt missing')
            elif completion139:
                require(ids[row['review']] not in frozen_ids and receipt['kind'] == 'signed_issue_comment'
                    and receipt['commit'] == scope_source['commit']
                    and receipt['url'] == ('https://github.com/' + before['repository'] + '/pull/' + str(scope_source['pull_request']) + '#issuecomment-' + str(receipt['id'])), 'Map 1.39 exact signed receipt missing')
            elif completion138:
                require(ids[row['review']] not in frozen_ids and receipt['kind'] == 'signed_issue_comment'
                    and receipt['commit'] == scope_source['commit']
                    and receipt['url'] == ('https://github.com/' + before['repository'] + '/pull/' + str(scope_source['pull_request']) + '#issuecomment-' + str(receipt['id'])), 'Map 1.38 exact signed receipt missing')
            elif completion137:
                require(ids[row['review']] not in frozen_ids and receipt['kind'] == 'signed_issue_comment'
                    and receipt['commit'] == scope_source['commit']
                    and receipt['url'] == ('https://github.com/' + before['repository'] + '/pull/' + str(scope_source['pull_request']) + '#issuecomment-' + str(receipt['id'])), 'Map 1.37 exact signed receipt missing')
            elif partial136:
                require(receipt["commit"] == scope_source["commit"] == plan["source_main"]["commit"]
                        and receipt["url"] == ("https://github.com/" + before["repository"] + "/pull/"
                            + str(scope_source["pull_request"]) + "#issuecomment-" + str(receipt["id"])),
                        "Map 1.36 requires exact signed issue-comment receipt")
            elif mixed135:
                require(ids[row["review"]] not in frozen_ids and isinstance(receipt, dict)
                        and receipt == next(d["review_receipt"] for d in AUTH_135["rows"] if d["atom"]==atom)
                        and receipt["kind"] == "signed_issue_comment" and type(receipt["id"]) is int
                        and receipt["commit"] == scope_source["commit"]
                        and receipt["url"] == ("https://github.com/" + before["repository"] + "/pull/"
                            + str(scope_source["pull_request"]) + "#issuecomment-" + str(receipt["id"])),
                        "Map 1.35 requires exact signed issue-comment receipt")
            elif completion134:
                require(ids[row["review"]] not in frozen_ids and isinstance(receipt, dict)
                        and receipt == AUTH_134["row"]["review_receipt"]
                        and receipt["kind"] == "signed_issue_comment" and type(receipt["id"]) is int
                        and receipt["commit"] == scope_source["commit"]
                        and receipt["url"] == ("https://github.com/" + before["repository"] + "/pull/"
                            + str(scope_source["pull_request"]) + "#issuecomment-" + str(receipt["id"])),
                        "Map 1.34 requires exact signed issue-comment receipt")
            elif completion133:
                require(ids[row["review"]] not in frozen_ids and isinstance(receipt, dict)
                        and set(receipt) == {"kind","id","commit","url","author_id","author_login"}
                        and receipt == AUTH_133["row"]["review_receipt"]
                        and receipt["kind"] == "signed_pull_request" and type(receipt["id"]) is int
                        and receipt["commit"] == scope_source["commit"]
                        and receipt["url"] == ("https://github.com/" + before["repository"] + "/pull/"
                            + str(scope_source["pull_request"])),
                        "Map 1.33 requires exact signed PR artifact receipt")
            else:
                require(ids[row["review"]] not in frozen_ids and isinstance(receipt, dict)
                        and set(receipt) == {"id", "commit", "url"}
                        and type(receipt["id"]) is int and receipt["id"] > 0
                        and receipt["commit"] == scope_source["commit"]
                        and receipt["url"] == ("https://github.com/" + before["repository"] + "/pull/"
                            + str(scope_source["pull_request"]) + "#pullrequestreview-" + str(receipt["id"])),
                        version + (" needs a new exact cross-family partial scope receipt" if partial123 or partial125 or partial126 or partial127 else
                                   " needs a new exact cross-family completion scope receipt"))
            if completion121 or completion122 or completion130 or completion131 or completion132 or completion133 or completion134 or completion137 or completion138 or completion139 or completion140 or mixed135:
                require(ids[row["review"]] not in completion_scope_ids and receipt["id"] not in completion_receipt_ids,
                        version + " requires independent distinct scope sources and review receipt IDs")
                completion_scope_ids.add(ids[row["review"]])
                completion_receipt_ids.add(receipt["id"])
            if completion124:
                # These exact main-available proofs were used for different gates.
                # Newly attributing them to F10 is not a second global registration.
                required = {
                    "e6c74f97cff343d1b7793235e10b51cb221604a7:n1/research/overlap_adjoint_20261205/overlap_norm_charges_dec26.md": "1e98715c10fbfb5ad50f63ccba0405e9e37b9994",
                    "048558646bdc30e3eb482544af1bbd858d85ad4b:n1/research/overlap_adjoint_20261205/overlap_stress_generators_dec26.md": "fab02bb6850cad013f7e8b148a10a9d72a59de5b",
                }
                old_target_refs = {x["source"] for x in st["closure_evidence"]}
                require(set(required) <= {ids[p] for p in row["proofs"]}
                        and set(required) <= frozen_ids
                        and not (set(required) & old_target_refs)
                        and all(registered[sid]["blob_sha"] == digest
                                and registered[sid]["kind"] == "proof_note"
                                and registered[sid]["availability"] == "assessed_main"
                                for sid,digest in required.items()),
                        "1.24 requires the immutable norm and stress proofs new to F10 closure evidence")
                fresh_proof = True
            elif partial125:
                required = "82e8d03d9615ad760c4da7bd52249b7753255c2b:n1/research/overlap_adjoint_20261205/overlap_field_equations_dec26.md"
                fresh_proof = (required in {ids[p] for p in row["proofs"]}
                               and required not in frozen_ids
                               and registered[required]["blob_sha"] == "03137729b0077af437f84542206828fbeeda1e5b"
                               and registered[required]["kind"] == "proof_note"
                               and registered[required]["availability"] == "assessed_main")
                require(fresh_proof, "1.25 requires the exact independently reviewed E10.2 proof (#927)")
            elif partial126:
                # Exact independently accepted reviewer-clarified #932 source; origin preserved.
                required = "be2ff5dd8e85d969dfbc1c4515bb3caec5cc2a75:n1/research/overlap_adjoint_20261205/overlap_complete_breaking_dec26.md"
                fresh_proof = (required in {ids[p] for p in row["proofs"]}
                               and required not in frozen_ids
                               and registered[required]["blob_sha"] == "5a929d45142dc5b2042a37236fb186f63c0bc7cb"
                               and registered[required]["kind"] == "proof_note"
                               and registered[required]["availability"] == "assessed_main")
                require(fresh_proof, "1.26 requires the exact independently reviewed E08.2 proof (#932)")
            elif partial127:
                # Original Claude proof and independent exact finite audit published via #941.
                # Only these fresh immutable proof and scope origins justify the E15.2 increment.
                required = "2e716081d464ba090563eb3f58d2389602e54cbc:n1/research/overlap_adjoint_20261205/overlap_ward_numbers_dec26.md"
                required_scope = "9d9fb2024cbf2871a7e2713158746772f06142cb:n1/research/overlap_adjoint_20261205/overlap_ward_numbers_exact_audit_dec26.md"
                fresh_proof = ({ids[p] for p in row["proofs"]} == {required}
                               and required not in frozen_ids
                               and registered[required]["blob_sha"] == "104952de812bf6e26c15c6c6e9cc9f2222f0ff49"
                               and registered[required]["kind"] == "proof_note"
                               and registered[required]["availability"] == "assessed_main")
                require(fresh_proof, "1.27 requires the exact independently reviewed E15.2 proof (#938/#941)")
                require(ids[row["review"]] == required_scope
                        and scope_source["blob_sha"] == "658bfd36cfc0953c232cd3e34042e20db7547cdf"
                        and scope_source["pull_request"] == 941
                        and receipt["id"] == 6515458380,
                        "1.27 requires the exact independently reviewed E15.2 scope receipt (#941)")
            elif partial136:
                fresh_proof = frozen_ids.isdisjoint(ids.values())
                require(fresh_proof, "Map 1.36 evidence must be new to the frozen ledger")
            elif mixed135:
                fresh_proof = row in AUTH_135["rows"] and any(ids[p] not in frozen_ids for p in row["proofs"])
                require(fresh_proof, "Map 1.35 exact new proof set changed")
            elif completion134:
                fresh_proof = row == AUTH_134["row"] and any(ids[p] not in frozen_ids for p in row["proofs"])
                require(fresh_proof, "Map 1.34 exact new E13.2 proof set changed")
            elif completion133:
                fresh_proof = row == AUTH_133["row"] and any(ids[p] not in frozen_ids for p in row["proofs"])
                require(fresh_proof, "Map 1.33 exact new E14.2 proof set changed")
            elif completion131 or completion132:
                authority = (AUTH_132 if completion132 else AUTH_131)[atom]
                supplied = {ids[p]: (registered[ids[p]]["blob_sha"], registered[ids[p]]["pull_request"],
                                     row["proof_sections"][p]) for p in row["proofs"]}
                fresh_proof = supplied == authority["proofs"] and any(sid not in frozen_ids for sid in supplied)
                require(fresh_proof, "Map " + version + " exact new proof set changed: " + atom)
                require((ids[row["review"]], scope_source["blob_sha"], scope_source["pull_request"], receipt["id"],
                         row["reviewer"], row["reviewer_family"], row["author_family"], row["review_sections"])
                        == authority["review"], "Map " + version + " exact signed scope receipt changed: " + atom)
            elif completion130:
                authority = AUTH_130[atom]
                supplied = {ids[p]: (registered[ids[p]]["blob_sha"], registered[ids[p]]["pull_request"],
                                     row["proof_sections"][p]) for p in row["proofs"]}
                fresh_proof = supplied == authority["proofs"] and any(sid not in frozen_ids for sid in supplied)
                require(fresh_proof, "Map 1.30 exact new proof set changed: " + atom)
                require((ids[row["review"]], scope_source["blob_sha"], scope_source["pull_request"], receipt["id"],
                         row["reviewer"], row["reviewer_family"], row["author_family"], row["review_sections"])
                        == authority["review"], "Map 1.30 exact signed scope receipt changed: " + atom)
            elif completion129:
                prefix = "d66dfdfc182861d55ea0725a51779b3faa8653a5:n1/research/overlap_adjoint_20261205/"
                required = prefix + "np-same-chiral-surface-filter-proof-dec27.md"
                scope = prefix + "overlap_common_charges_cross_family_review_dec26.md"
                fresh_proof = ({ids[p] for p in row["proofs"]} == {required}
                               and required not in frozen_ids
                               and registered[required]["blob_sha"] == "2e437203a27458bef6c1961dc0aa23c30f12e3b0"
                               and registered[required]["pull_request"] == 968
                               and registered[required]["kind"] == "proof_note"
                               and registered[required]["availability"] == "assessed_main")
                require(fresh_proof, "1.29 exact reviewed F09 surface proof required")
                require(ids[row["review"]] == scope and scope_source["blob_sha"] == "27782b13f59c21501a295e8473c0ea3b47afe4fe"
                        and scope_source["pull_request"] == 968 and receipt["id"] == 6517343812
                        and model_family(row["reviewer_family"]) == "anthropic"
                        and model_family(row["author_family"]) == "openai"
                        and row["review_sections"].startswith("§1 PR 963:"),
                        "1.29 exact signed Claude F09 review and receipt required")
            elif mixed128:
                # The exact cross-family review explicitly evaluates four existing leaves.
                # A shared receipt is allowed ONLY for this fixed set and exact pinned proof bytes.
                prefix = "n1/research/overlap_adjoint_20261205/"
                required_scope = "3c9b014d31aa13bc3e9c410446842cf9cca94cd9:" + prefix + "overlap_schedule_review_claude_dec26.md"
                require(ids[row["review"]] == required_scope
                        and scope_source["blob_sha"] == "3d19e0b78335123c5b99584c9952d0ee784074d5"
                        and scope_source["pull_request"] == 945 and receipt["id"] == 6515970024
                        and model_family(row["reviewer_family"]) == "anthropic"
                        and model_family(row["author_family"]) == "openai",
                        "1.28 requires the exact Claude review covering the four decisions")
                regular, joint = MIXED_128_PROOFS[atom]
                required = {}
                for family, commit, names, hashes in (
                    ("schedule", "690e8d8e13649a4c33da63ef1cf564dcaf9dfb7d", regular, SCHEDULE_128),
                    ("joint_schedule", "50cb16c8193adf2cec89e1b2b0b6bd06c5418099", joint, JOINT_128)):
                    for name in names:
                        required[commit + ":" + prefix + "overlap_" + family + "_" + name + "_dec26.md"] = hashes[name]
                prior_refs = {x["source"] for x in st["closure_evidence"]}
                fresh_proof = ({ids[p] for p in row["proofs"]} == set(required)
                               and not (set(required) & (prior_refs | frozen_ids))
                               and all(registered[sid]["blob_sha"] == digest
                                       and registered[sid]["kind"] == "proof_note"
                                       and registered[sid]["availability"] == "assessed_main"
                                       and registered[sid]["pull_request"] == (939 if sid.startswith("690e8d8e") else 943)
                                       for sid,digest in required.items()))
                require(fresh_proof, "1.28 requires exact reviewed proof set new to " + atom)
                require(row["review_sections"].startswith("§2 " if atom == "D03.2.2" else "§3 " + atom + " "),
                        "1.28 requires the atom-specific section of the shared review")
            else:
                fresh_proof = any(ids[p] not in frozen_ids for p in row["proofs"])
            require(fresh_proof
                    and isinstance(row["review_sections"], str) and row["review_sections"].strip()
                    and all(isinstance(v,str) and v.strip() for v in row["proof_sections"].values()),
                    version + (" partial reassessment requires new direct proof with exact sections" if partial123 or partial125 or partial126 or partial127 else
                               " completion requires new direct proof with exact sections"))
        used.update((row["review"], *row["proofs"]))
        scope_ref = dict(source=ids[row["review"]], sections=row["review_sections"],
                         scope=("Contextual original-scope note; independent cross-family signed issue-comment review bound in this decision for " if mixed135 or partial136 or completion137 or completion138 or completion139 or completion140 else "Independent cross-family grade scope review for ") + atom)
        closure = [dict(source=ids[p], sections=row["proof_sections"][p],
                        scope="Proof support within the independently reviewed " + atom + " scope only")
                   for p in row["proofs"]] + [scope_ref]
        for item in closure:
            if not any(q["source"] == item["source"] for q in st["closure_evidence"]):
                st["closure_evidence"].append(item)
        if row_completion:
            for key in ("grade", "grade_basis", "grade_review", "partial_status_review"):
                st.pop(key, None)
            st.update(status="complete", closure_note=row["grade_basis"],
                      hypothesis_checks=row["hypothesis_checks"], excluded_claims=row["excluded_claims"],
                      remaining_condition="", next_action=row["next_action"],
                      completion_status_review=ids[row["review"]])
            rows.append(dict(route=route, atom=atom, weight=weight, prior_grade=F(row["prior_grade"]), grade=F(1),
                             scope_review=ids[row["review"]], review_receipt=row["review_receipt"],
                             status="complete", prior_status="partial"))
            completion_gains[route] += weight
        else:
            st.update(grade=F(3,4), grade_basis=row["grade_basis"],
                      grade_review=dict(reviewer=row["reviewer"], reviewer_family=row["reviewer_family"],
                                        author_family=row["author_family"], evidence=[scope_ref]))
            rows.append(dict(route=route, atom=atom, weight=weight, prior_grade=F(1,2), grade=F(3,4),
                             scope_review=ids[row["review"]], review_receipt=row["review_receipt"],
                             status="partial", prior_status="partial"))
        gains[route] += weight * (F(row["grade"])-F(row["prior_grade"]))
    if completion or partial123 or partial125 or partial126 or partial127 or mixed128 or mixed135 or partial136:
        require(used == set(ids), version + " has unused scoped sources")

    rev = dict(from_map_version=plan["predecessor"], to_map_version=version, kind="graded_scope_reassessment",
               date=plan["date"], timezone=plan["timezone"], human_operator=plan["human_operator"],
               implementation_author=plan["implementation_author"], review_status=status, distinct_code_review=status,
               parent_commit=main["commit"], previous_assessed_main=before["assessed_main"], source_main=main["commit"],
               previous_ledger_blob=plan["archive"]["n1/milestones/ledger.json"],
               previous_assessment_path="history/map_" + plan["predecessor"].replace(".", "_") + "/assessment.json",
               previous_assessment_blob=plan["archive"]["n1/milestones/assessment.json"],
               criteria_and_decisions_blob=blob(raw_plan),
               previous_route_scores_rational=old["route_scores_rational"],
               previous_main_only_route_scores_rational=old["main_only_route_scores_rational"],
               accounting_change_reason=('Cross-family reviewed completion of existing adjoint overlap D01.2 on the unchanged original selected physical sharp low/high spectral-window criterion, one common calibrated residual-to-zero trajectory, and exact normalized common contact prescription; no criterion, weight, route or scoring-rule change.' if completion140 else 'Cross-family reviewed completion of existing adjoint overlap E07.2 on the unchanged original full physical source hierarchy, complete normalized defect, actual reconstruction replacement and common contact prescription; no criterion, weight, route or scoring-rule change.' if completion139 else 'Cross-family reviewed completion of existing adjoint overlap E12.2 on the unchanged original full renormalized supercurrent generator and degree-prescription contact scope; no criterion, weight, route or scoring-rule change.' if completion138 else 'Cross-family reviewed completion of existing adjoint overlap E08.2 and E10.2 on unchanged original criteria, weights, routes and scoring rules.' if completion137 else REASON_135 if mixed135 else MIXED_128_REASON if mixed128 else
                                         COMPLETION_134_REASON if completion134 else
                                         COMPLETION_133_REASON if completion133 else
                                         COMPLETION_132_REASON if completion132 else
                                         COMPLETION_131_REASON if completion131 else
                                         COMPLETION_130_REASON if completion130 else
                                         COMPLETION_129_REASON if completion129 else
                                         COMPLETION_124_REASON if completion124 else
                                         COMPLETION_122_REASON if completion122 else
                                         COMPLETION_121_REASON if completion121 else
                                         COMPLETION_REASON if completion else REASON),
               prior_graded_revision=before["scoring_revision"],
               arithmetic_receipt=ids[plan["decisions"][0]["review"]], proof_decisions=rows)
    verified = None
    if not candidate:
        verified = pins["verify_review"](plan, root=root)
        pins["verify_programs"](plan, verified, root=root)
        rev["implementation_review"] = verified["record"]
    expected_ledger["scoring_revision"] = rev
    require(same(live, expected_ledger), "incremental grade ledger changed prior or unreviewed records")
    # Independent route, category, main-availability, count and coverage recount.
    actual = api["grade_totals"](live)
    if mixed135:
        status_expected = copy.deepcopy(prior["statuses"])
        status_expected["adjoint_overlap"]["partial"] -= completed_count
        status_expected["adjoint_overlap"]["complete"] += completed_count
        require(actual["explicit"] == prior["explicit"] + 1 - completed_count
                and same(actual["statuses"], status_expected)
                and same(actual["complete"], {r:prior["complete"][r]+completion_gains[r] for r in route_ids})
                and actual["grade_counts"]["adjoint_overlap"] == {"0":0,"1":98,"3/4":4,"1/2":1,"1/4":0},
                "1.35 invalid mixed frontier or count")
    elif mixed128:
        status_expected = copy.deepcopy(prior["statuses"])
        status_expected["adjoint_overlap"]["partial"] -= completed_count
        status_expected["adjoint_overlap"]["complete"] += completed_count
        require(actual["explicit"] == prior["explicit"] + 1 - completed_count
                and same(actual["statuses"], status_expected)
                and same(actual["complete"], {r:prior["complete"][r]+completion_gains[r] for r in route_ids})
                and actual["grade_counts"]["adjoint_overlap"] == {"0":0,"1":82,"3/4":18,"1/2":3,"1/4":0},
                "1.28 invalid mixed frontier or count")
    elif completion:
        status_expected = copy.deepcopy(prior["statuses"])
        status_expected["adjoint_overlap"]["partial"] -= completed_count
        status_expected["adjoint_overlap"]["complete"] += completed_count
        if completion140:
            # Counter's actual independent traversal has no key when the last
            # partial leaf disappears; compare the exact sparse representation.
            require(status_expected["adjoint_overlap"]["partial"] == 0
                    and actual["statuses"]["adjoint_overlap"]["partial"] == 0,
                    "Map 1.40 unexpectedly retains a partial atom")
            del status_expected["adjoint_overlap"]["partial"]
        require(actual["explicit"] == prior["explicit"] - completed_count + (1 if completion132 else 0)
                and same(actual["statuses"], status_expected)
                and same(actual["complete"], {r:prior["complete"][r]+completion_gains[r] for r in route_ids})
                and actual["grade_counts"]["adjoint_overlap"] == {"0":0,"1":103 if completion140 else 102 if completion139 else 101 if completion138 else 100 if completion137 else 96 if completion134 else 95 if completion133 else 94 if completion132 else 91 if completion131 else 87 if completion130 else 83 if completion129 else 79 if completion124 else 78 if completion122 else 76 if completion121 else 74,
                    "3/4":0 if completion140 else 1 if completion139 else 2 if completion138 else 3 if completion137 else 5 if completion134 else 6 if completion133 else 7 if completion132 else 9 if completion131 else 13 if completion130 else 17 if completion129 or completion124 or completion122 else 19 if completion121 else 21,
                    "1/2":0 if completion137 or completion138 or completion139 or completion140 else 2 if completion132 or completion133 or completion134 else 3 if completion129 or completion130 or completion131 else 7 if completion124 else 8,"1/4":0},
                version + " invalid completion frontier or count")
    else:
        require(actual["explicit"] == prior["explicit"] + len(rows)
                and same(actual["statuses"], prior["statuses"]) and same(actual["complete"], prior["complete"]),
                "incremental grade cannot change completed weights or statuses")
    for route in route_ids:
        require(prior["scores"][route] == old["route_scores"][route]
                and prior["main"][route] == old["main_only_route_scores"][route]
                and prior["complete"][route] == old["route_credit_breakdown"][route]["completed_weight"]
                and actual["scores"][route] == prior["scores"][route]+gains[route]
                and actual["main"][route] == prior["main"][route]+gains[route],
                "incremental grade arithmetic or main-availability mismatch for " + route)
    require(prior["coverage"] == old["cross_route_coverage"]
            and prior["main_coverage"] == old["main_only_cross_route_coverage"]
            and prior["explicit"] == old["explicit_grade_count"]
            and same(prior["grade_counts"], old["grade_counts"])
            and same(prior["audit"], old["direct_evidence_audit"]["live"]),
            "incremental predecessor recount mismatch")
    for cat in old["categories"]:
        require(same(cat["scores"], prior["categories"][cat["id"]]), "prior category recount mismatch")
    if version == "1.14.0":
        require(gains["adjoint_overlap"] == F(1,5) and actual["scores"]["adjoint_overlap"] == F(1629,20)
                and actual["complete"]["adjoint_overlap"] == F(297,5),
                "incorrect authorized 1.14 E14.2 arithmetic")

    if version == "1.20.0":
        require(gains["adjoint_overlap"] == F(1,2) and actual["scores"]["adjoint_overlap"] == F(175,2)
                and actual["complete"]["adjoint_overlap"] == F(307,5)
                and actual["explicit"] == 21
                and actual["coverage"] == actual["main_coverage"] == F(175,2),
                "1.20 incorrect authorized F02 arithmetic")
    if completion121:
        require(gains["adjoint_overlap"] == F(3,4) and completion_gains["adjoint_overlap"] == F(3)
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(353,4)
                and actual["complete"]["adjoint_overlap"] == F(322,5) and actual["explicit"] == 19
                and actual["coverage"] == actual["main_coverage"] == F(353,4)
                and actual["categories"]["F"]["adjoint_overlap"] == F(25,2)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "1.21 incorrect authorized F04/F08 arithmetic")
    if completion122:
        require(gains["adjoint_overlap"] == F(1,2) and completion_gains["adjoint_overlap"] == F(2)
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(355,4)
                and actual["complete"]["adjoint_overlap"] == F(332,5) and actual["explicit"] == 17
                and actual["coverage"] == actual["main_coverage"] == F(355,4)
                and actual["categories"]["F"]["adjoint_overlap"] == F(13)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "1.22 incorrect authorized F03/F07 arithmetic")
    if partial123:
        require(gains["adjoint_overlap"] == F(2,5) and completion_gains["adjoint_overlap"] == 0
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(1783,20)
                and actual["complete"]["adjoint_overlap"] == F(332,5) and actual["explicit"] == 18
                and actual["grade_counts"]["adjoint_overlap"] == {"0":0,"1":78,"3/4":18,"1/2":7,"1/4":0}
                and actual["coverage"] == actual["main_coverage"] == F(1783,20)
                and actual["categories"]["E"]["adjoint_overlap"] == F(79,5)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "1.23 incorrect authorized E13.2 arithmetic")
    if completion124:
        require(gains["adjoint_overlap"] == F(1,2) and completion_gains["adjoint_overlap"] == F(2)
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(1793,20)
                and actual["complete"]["adjoint_overlap"] == F(342,5) and actual["explicit"] == 17
                and actual["coverage"] == actual["main_coverage"] == F(1793,20)
                and actual["categories"]["F"]["adjoint_overlap"] == F(27,2)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "1.24 incorrect authorized F10 arithmetic")
    if partial125:
        require(gains["adjoint_overlap"] == F(1,5) and completion_gains["adjoint_overlap"] == 0
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(1797,20)
                and actual["complete"]["adjoint_overlap"] == F(342,5) and actual["explicit"] == 18
                and actual["grade_counts"]["adjoint_overlap"] == {"0":0,"1":79,"3/4":18,"1/2":6,"1/4":0}
                and actual["coverage"] == actual["main_coverage"] == F(1797,20)
                and actual["categories"]["E"]["adjoint_overlap"] == F(16)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "1.25 incorrect authorized E10.2 arithmetic")
    if partial126:
        require(gains["adjoint_overlap"] == F(2,5) and completion_gains["adjoint_overlap"] == 0
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(361,4)
                and actual["complete"]["adjoint_overlap"] == F(342,5) and actual["explicit"] == 19
                and actual["grade_counts"]["adjoint_overlap"] == {"0":0,"1":79,"3/4":19,"1/2":5,"1/4":0}
                and actual["coverage"] == actual["main_coverage"] == F(361,4)
                and actual["categories"]["E"]["adjoint_overlap"] == F(82,5)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "1.26 incorrect authorized E08.2 arithmetic")
    if partial127:
        require(gains["adjoint_overlap"] == F(1,5) and completion_gains["adjoint_overlap"] == 0
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(1809,20)
                and actual["complete"]["adjoint_overlap"] == F(342,5) and actual["explicit"] == 20
                and actual["grade_counts"]["adjoint_overlap"] == {"0":0,"1":79,"3/4":20,"1/2":4,"1/4":0}
                and actual["coverage"] == actual["main_coverage"] == F(1809,20)
                and actual["categories"]["E"]["adjoint_overlap"] == F(83,5)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "1.27 incorrect authorized E15.2 arithmetic")
    if partial136:
        require(gains["adjoint_overlap"] == F(2,5) and completion_gains["adjoint_overlap"] == 0
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(1963,20)
                and actual["complete"]["adjoint_overlap"] == F(463,5) and actual["explicit"] == 5
                and actual["grade_counts"]["adjoint_overlap"] == {"0":0,"1":98,"3/4":5,"1/2":0,"1/4":0}
                and actual["coverage"] == actual["main_coverage"] == F(1963,20)
                and actual["categories"]["D"]["adjoint_overlap"] == F(98,5)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "Map 1.36 incorrect authorized D01.2 arithmetic")
    if mixed135:
        require(gains["adjoint_overlap"] == F(17,20) and completion_gains["adjoint_overlap"] == F(8,5)
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(391,4)
                and actual["complete"]["adjoint_overlap"] == F(463,5) and actual["explicit"] == 4
                and actual["coverage"] == actual["main_coverage"] == F(391,4)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "Map 1.35 incorrect authorized arithmetic")
    if completion140:
        require(gains['adjoint_overlap'] == F(2,5) and completion_gains['adjoint_overlap'] == F(8,5)
                and actual['scores']['adjoint_overlap'] == actual['main']['adjoint_overlap'] == F(100)
                and actual['complete']['adjoint_overlap'] == F(100) and actual['explicit'] == 0
                and actual['coverage'] == actual['main_coverage'] == F(100)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != 'adjoint_overlap'), 'Map 1.40 wrong exact arithmetic')
    if completion139:
        require(gains['adjoint_overlap'] == F(9,20) and completion_gains['adjoint_overlap'] == F(9,5)
                and actual['scores']['adjoint_overlap'] == actual['main']['adjoint_overlap'] == F(498,5)
                and actual['complete']['adjoint_overlap'] == F(492,5) and actual['explicit'] == 1
                and actual['coverage'] == actual['main_coverage'] == F(498,5)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != 'adjoint_overlap'), 'Map 1.39 wrong exact arithmetic')
    if completion138:
        require(gains['adjoint_overlap'] == F(2,5) and completion_gains['adjoint_overlap'] == F(8,5)
                and actual['scores']['adjoint_overlap'] == actual['main']['adjoint_overlap'] == F(1983,20)
                and actual['complete']['adjoint_overlap'] == F(483,5) and actual['explicit'] == 2
                and actual['coverage'] == actual['main_coverage'] == F(1983,20)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != 'adjoint_overlap'), 'Map 1.38 wrong exact arithmetic')
    if completion137:
        require(gains['adjoint_overlap'] == F(3,5) and completion_gains['adjoint_overlap'] == F(12,5)
                and actual['scores']['adjoint_overlap'] == actual['main']['adjoint_overlap'] == F(395,4)
                and actual['complete']['adjoint_overlap'] == F(95) and actual['explicit'] == 3
                and actual['coverage'] == actual['main_coverage'] == F(395,4)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != 'adjoint_overlap'), 'Map 1.37 wrong exact arithmetic')
    if completion134:
        require(gains["adjoint_overlap"] == F(2,5) and completion_gains["adjoint_overlap"] == F(8,5)
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(969,10)
                and actual["complete"]["adjoint_overlap"] == F(91) and actual["explicit"] == 5
                and actual["coverage"] == actual["main_coverage"] == F(969,10)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "Map 1.34 incorrect authorized arithmetic")
    if completion133:
        require(gains["adjoint_overlap"] == F(1,5) and completion_gains["adjoint_overlap"] == F(4,5)
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(193,2)
                and actual["complete"]["adjoint_overlap"] == F(447,5) and actual["explicit"] == 6
                and actual["coverage"] == actual["main_coverage"] == F(193,2)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "Map 1.33 incorrect authorized arithmetic")
    if completion132:
        require(gains["adjoint_overlap"] == F(17,10) and completion_gains["adjoint_overlap"] == F(24,5)
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(963,10)
                and actual["complete"]["adjoint_overlap"] == F(443,5) and actual["explicit"] == 7
                and actual["coverage"] == actual["main_coverage"] == F(963,10)
                and actual["categories"]["D"]["adjoint_overlap"] == F(96,5)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "Map 1.32 incorrect authorized arithmetic")
    if completion131:
        require(gains["adjoint_overlap"] == F(1) and completion_gains["adjoint_overlap"] == F(4)
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(473,5)
                and actual["complete"]["adjoint_overlap"] == F(419,5) and actual["explicit"] == 9
                and actual["coverage"] == actual["main_coverage"] == F(473,5)
                and actual["categories"]["D"]["adjoint_overlap"] == F(35,2)
                and actual["categories"]["E"]["adjoint_overlap"] == F(171,10)
                and actual["categories"]["F"]["adjoint_overlap"] == F(15)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "Map 1.31 incorrect authorized arithmetic")
    if completion130:
        require(gains["adjoint_overlap"] == F(31,20) and completion_gains["adjoint_overlap"] == F(31,5)
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(468,5)
                and actual["complete"]["adjoint_overlap"] == F(399,5) and actual["explicit"] == 13
                and actual["coverage"] == actual["main_coverage"] == F(468,5)
                and actual["categories"]["D"]["adjoint_overlap"] == F(69,4)
                and actual["categories"]["E"]["adjoint_overlap"] == F(83,5)
                and actual["categories"]["F"]["adjoint_overlap"] == F(59,4)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "Map 1.30 incorrect authorized arithmetic")
    if completion129:
        require(gains["adjoint_overlap"] == F(1,2) and completion_gains["adjoint_overlap"] == F(2)
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(1841,20)
                and actual["complete"]["adjoint_overlap"] == F(368,5) and actual["explicit"] == 17
                and actual["coverage"] == actual["main_coverage"] == F(1841,20)
                and actual["categories"]["F"]["adjoint_overlap"] == F(14)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "1.29 incorrect authorized F09 arithmetic")
    if mixed128:
        require(gains["adjoint_overlap"] == F(11,10) and completion_gains["adjoint_overlap"] == F(16,5)
                and actual["scores"]["adjoint_overlap"] == actual["main"]["adjoint_overlap"] == F(1831,20)
                and actual["complete"]["adjoint_overlap"] == F(358,5) and actual["explicit"] == 18
                and actual["coverage"] == actual["main_coverage"] == F(1831,20)
                and actual["categories"]["D"]["adjoint_overlap"] == F(329,20)
                and all(gains[r] == completion_gains[r] == 0 for r in route_ids if r != "adjoint_overlap"),
                "1.28 incorrect authorized mixed arithmetic")
    expected = copy.deepcopy(old)
    if completion or mixed128 or mixed135:
        # Refined parents retain their original aggregate scientific status.
        for counts_key in (("atomic_status_counts",) if (mixed128 or mixed135 or completion137 or completion138 or completion139 or completion140) else ("status_counts", "atomic_status_counts")):
            # D03.2.2 is a leaf of a frozen historical aggregate; seven other
            # Map 1.30 decisions are unsplit top-level milestones.
            count = (0 if completion133 or completion134 else 2 if completion132 else 3) if (completion130 or completion132 or completion133 or completion134) and counts_key == "status_counts" else completed_count
            expected[counts_key]["adjoint_overlap"]["partial"] -= count
            expected[counts_key]["adjoint_overlap"]["complete"] += count
    expected.update(map_version=version, assessment_date=rev["date"],
                    assessment_state=assessment["assessment_state"], scoring_revision=rev,
                    route_scores=actual["scores"], main_only_route_scores=actual["main"],
                    headline_score=max(actual["scores"].values()), main_only_headline_score=max(actual["main"].values()),
                    cross_route_coverage=actual["coverage"], main_only_cross_route_coverage=actual["main_coverage"],
                    grade_counts=actual["grade_counts"], explicit_grade_count=actual["explicit"])
    expected["route_scores_rational"] = {r:rational(v) for r,v in actual["scores"].items()}
    expected["main_only_route_scores_rational"] = {r:rational(v) for r,v in actual["main"].items()}
    expected["headline_score_rational"] = rational(expected["headline_score"])
    expected["route_credit_breakdown"] = {r:dict(completed_weight=actual["complete"][r],
                                                graded_incomplete_credit=actual["scores"][r]-actual["complete"][r])
                                           for r in route_ids}
    for category in expected["categories"]:
        category["scores"] = actual["categories"][category["id"]]
    for row in rows:
        atom, route, weight = row["atom"], row["route"], row["weight"]
        names = atom.split(".")
        if len(names) == 1:
            require(atom not in expected["refined_milestones"], "cannot grade a refined parent")
            continue
        top = expected["refined_milestones"][names[0]]
        closing = (mixed128 or mixed135 or completion130 or completion132 or completion133 or completion134 or completion137 or completion138 or completion139 or completion140) and row["status"] == "complete"
        require(top["atomic_part_route_grades"][atom][route] == ("3/4" if closing else "1/2")
                and top["atomic_part_route_statuses"][atom][route] == "partial", "incorrect parent atomic predecessor")
        top["atomic_part_route_grades"][atom][route] = "1" if closing else "3/4"
        if closing and completion130:
            require(atom == "D03.2.2" and len(names) == 3,
                    "Map 1.30 exact nested closure changed")
            nested = top["nested_refinements"]["D03.2"]
            require(nested["part_route_statuses"][atom][route] == "partial",
                    "Map 1.30 nested predecessor status changed")
            top["atomic_part_route_statuses"][atom][route] = "complete"
            nested["part_route_statuses"][atom][route] = "complete"
            require(all(q[route] == "complete" for q in top["atomic_part_route_statuses"].values())
                    and all(q[route] == "complete" for q in nested["part_route_statuses"].values()),
                    "Map 1.30 nested parent still has incomplete leaves")
            # Frozen aggregate parent status and D03.2 top-level part status remain unchanged.
        elif closing:
            require(len(names) == 2 and top["part_route_statuses"][atom][route] == "partial",
                    "1.28 expects direct last-child completion")
            for field in ("part_route_statuses", "atomic_part_route_statuses"):
                top[field][atom][route] = "complete"
                require(all(q[route] == "complete" for q in top[field].values()),
                        "1.28 closing parent still has incomplete leaves")
            # Its aggregate scientific status is frozen by the current map.
        for depth in range(1, len(names)):
            key = ".".join(names[:depth])
            parent = top if depth == 1 else top["nested_refinements"][key]
            parent["route_credit"][route] += weight/4
            parent["route_credit_rational"][route] = rational(parent["route_credit"][route])
    expected["direct_evidence_audit"] = dict(active_routes=list(ACTIVE_ROUTES),
        historical_routes=[r for r in old["route_scores"] if r not in ACTIVE_ROUTES],
        frozen=prior["audit"], live=actual["audit"])
    expected["physical_supplier_audit"] = dict(no_new_proof_route_scores_rational=old["route_scores_rational"],
        no_new_proof_main_only_route_scores_rational=old["main_only_route_scores_rational"],
        accounting_only_score_increment_rational={r:rational(0) for r in route_ids},
        new_mathematical_score_increment_rational={r:rational(completion_gains[r]/4 if (mixed128 or mixed135) else gains[r] if completion else 0) for r in route_ids},
        scope_grade_score_increment_rational={r:rational(gains[r]-completion_gains[r]/4 if (mixed128 or mixed135) else 0 if completion else gains[r]) for r in route_ids})
    if completion or mixed128 or mixed135:
        expected["physical_supplier_audit"]["completed_weight_increment_rational"] = {
            r:rational(completion_gains[r]) for r in route_ids}
    require(same(expected, assessment), "incremental assessment differs from independent exact recount")

    # Reconstruct the pending candidate from independently checked exact final
    # objects.  Candidate and reviewed project must share the archived metadata.
    pending_ledger, pending_assessment = copy.deepcopy(live), copy.deepcopy(assessment)
    for data in (pending_ledger, pending_assessment):
        data["scoring_revision"].update(review_status="pending", distinct_code_review="pending")
        data["scoring_revision"].pop("implementation_review", None)
    pending_assessment["assessment_state"] = "proposed"
    pending_project = copy.deepcopy(old_project)
    pending_project.update(observed_main=main["commit"], snapshot_date=plan["date"])
    # The protocol binds the branch name in the reviewed candidate project.
    branch = "dot/map-" + version.rsplit(".",1)[0].replace(".","-") + "-grade-transition"
    pending_project["milestone_source"] = dict(commit="0"*40, branch=branch, pull_request=0,
        assessment_path="n1/milestones/assessment.json", assessment_blob=blob(exact(pending_assessment)),
        assessed_main=main["commit"], proof_commit=main["commit"], pending_pins=["commit", "pull_request"])
    expected_project = copy.deepcopy(pending_project)
    if not candidate:
        final_source = project["milestone_source"]
        expected_project["milestone_source"].update(commit=final_source["commit"],
            pull_request=final_source["pull_request"], assessment_blob=blob(exact(assessment)))
        expected_project["milestone_source"].pop("pending_pins")
    require(same(project, expected_project), "incremental coordination project changed frozen metadata or pin pattern")
    if candidate:
        require(same(pending_ledger, live) and same(pending_assessment, assessment),
                "candidate contains published implementation claim")
    else:
        blobs = verified["blobs"]
        for path, doc in (("n1/milestones/ledger.json", pending_ledger),
                          ("n1/milestones/assessment.json", pending_assessment),
                          ("coordination/project.json", pending_project)):
            require(blobs[path] == blob(exact(doc)), "implementation receipt reviewed a different pending " + path)
    return old
