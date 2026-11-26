"""Check the wider mass cylinders and the temporal-prefix comparisons against their archived receipts."""

from fractions import Fraction as F
import hashlib
import json
from math import ceil
from pathlib import Path

from certify_full_link import archived_field

HERE = Path(__file__).resolve().parent


def shifted_gap(cert, field, mass):
    n = 7776
    assert cert["N"] == 6 and cert["dimension"] == n and cert["color_bits"] == 25
    assert (
        cert["integer_quaternion_sha256"]
        == hashlib.sha256(field.astype("<i4").tobytes()).hexdigest()
    )
    assert F(cert["mass"]) == mass
    stencil = F(84, 1 << 25)
    assert F(cert["physical_matrix_error"]) == stencil

    def gamma(k):
        return F(k, 2**53 - k)

    margins = []
    for tag in ("lower", "upper"):
        row = cert[tag]
        # Each of the two stored pivoted factors has this certified reconstruction bound.
        e = F(row["max_component_residual"])
        ld = F(row["norm_LD_upper"])
        l = F(row["norm_L_upper"])
        d = F(row["norm_D_upper"])
        error = 4 * n * e + 4 * gamma(16 * n + 64) * ld * l + 4 * gamma(32) * l * l * d
        units = ceil(error * (1 << 40))
        assert (
            units == row["error_upper_units_2m40"]
            and row["negative"] == cert["negative"]
        )
        margins.append(F(cert["shift"]) - stencil - F(units, 1 << 40))
    gap = min(margins)
    assert cert["certified"] and gap > 0 and gap == F(cert["margin"])
    assert (cert["negative"] - 3888) % 2 == 0
    assert cert["sign"] == (1 if (cert["negative"] - 3888) % 4 == 0 else -1)
    return gap


def verify():
    infos = json.loads((HERE.parent / "verified-fields.json").read_text())
    full = {
        r["seed"]: r for r in json.loads((HERE / "full-link-results.json").read_text())
    }
    wide = {
        r["seed"]: r["certificate"]
        for r in map(
            json.loads, (HERE / "wider-inertia.jsonl").read_text().splitlines()
        )
    }
    mixed = list(
        map(json.loads, (HERE / "mixed-temporal.jsonl").read_text().splitlines())
    )
    assert len(mixed) == 4 and len(wide) == len(full) == len(infos) == 2
    result = []
    for info in infos:
        seed = info["seed"]
        mass = F(info["mass"])
        a = 4 + mass
        field = archived_field(HERE.parent, seed, info["field_sha256"])
        cert = wide[seed]
        g = shifted_gap(cert, field, mass)
        assert (
            cert["sign"] == -1
            and cert["negative"] == info["negative"]
            and F(cert["shift"]) == F(1, 32)
        )
        radius = F(1, 8192)
        width = F(1, 512)
        b = 8 * radius + width
        M = (a + 16 / a) / g + 1 / a
        eta = F(full[seed]["projected_inverse_upper"])
        K = F(full[seed]["column_norm_upper"])
        perturbed = eta + K * K * b / (1 - M * b)
        full_inverse = M + 2 * K * K / (1 - 2 * eta)
        direct_gap = 1 / full_inverse - b
        baseline_gap = g - 64 * radius - (2 * a + width) * width
        assert (
            M * b < 1
            and perturbed < F(1, 5)
            and direct_gap > F(1, 2048)
            and baseline_gap > F(1, 128)
        )
        pair = sorted(
            (r for r in mixed if r["seed"] == seed), key=lambda r: r["temporal_prefix"]
        )
        assert len(pair) == 2
        site = pair[0]["site"]
        assert [r["site"] for r in pair] == [site, site]
        assert [r["temporal_prefix"] for r in pair] == [site, site + 1]
        assert [r["certificate"]["sign"] for r in pair] == [1, -1]
        prefix_gaps = []
        for r in pair:
            prefix = field.copy()
            prefix[r["temporal_prefix"] :, 0] = [1, 0, 0, 0]
            prefix_gaps.append(str(shifted_gap(r["certificate"], prefix, mass)))
        mixed_radius = F(1, 1 << 23)
        mixed_width = F(1, 1 << 19)
        mixed_gap = (
            min(map(F, prefix_gaps))
            - 64 * mixed_radius
            - (2 * a + mixed_width) * mixed_width
        )
        assert mixed_gap > F(1, 1 << 16)
        result.append(
            dict(
                seed=seed,
                center=str(mass),
                mass_radius=str(width),
                exterior_chord_radius=str(radius),
                central_schur_gap=str(g),
                baseline_tube_schur_gap_lower=str(baseline_gap),
                arbitrary_link_tube_singular_gap_lower=str(direct_gap),
                baseline_tube_projected_upper=str(perturbed),
                gauge_action_ceiling=ceil(
                    F(info["wilson_action_upper"]) + 4 * 7776 * radius + 12
                ),
                mixed_temporal_site=site,
                mixed_tube_chord_radius=str(mixed_radius),
                mixed_tube_mass_radius=str(mixed_width),
                mixed_tube_schur_gap_lower=str(mixed_gap),
                mixed_prefix_gaps=prefix_gaps,
                mixed_negative_inertias=[r["certificate"]["negative"] for r in pair],
            )
        )
    return result


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
