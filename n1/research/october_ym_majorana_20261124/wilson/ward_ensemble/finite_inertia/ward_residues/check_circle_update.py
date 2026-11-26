from pathlib import Path
import base64, gzip, hashlib, json, sys, time, zlib
import numpy as np
from one_link_ward import WilsonLinkCircle
from ward_circle import prefix_field, rational_links
from wilson_gauge import geometry


def frozen_circle(directory):
    chunks = bytearray()
    for l in gzip.decompress((directory / "cluster.rows.gz").read_bytes()).splitlines():
        raw, crc = l.rsplit(b" ", 1)
        assert zlib.crc32(raw) == int(crc)
        r = json.loads(raw)
        if r["seed"] == 810019 and r["kind"] == "field_chunk" and r["storage"] == "f64":
            assert len(chunks) == r["offset"]
            chunks.extend(base64.b64decode(r["payload"], validate=True))
    u = np.frombuffer(zlib.decompress(chunks), dtype="<f8").reshape(1296, 4, 4)
    fixture = []
    for line in (directory / "ward_residues/circle.rows").read_bytes().splitlines():
        raw, crc = line.rsplit(b" ", 1)
        assert zlib.crc32(raw) == int(crc)
        fixture.append(json.loads(raw))
    chart = next(r for r in fixture if r["kind"] == "chart")
    num, den = rational_links(u)
    for n, target in (
        (num, chart["numerator_sha256"]),
        (den, chart["denominator_sha256"]),
    ):
        assert hashlib.sha256(n.astype("<i8").tobytes()).hexdigest() == target
    q = num / den[..., None]
    varied_links = {r["link"] for r in fixture if r["kind"] == "phase"}
    assert varied_links == {4257}
    link = varied_links.pop()
    site, mu = divmod(link, 4)
    vec = q[site, mu, 1:]
    vec = vec / np.linalg.norm(vec)
    return fixture, prefix_field(q, link), vec, site, mu


def run(directory):
    fixture, links, vec, site, mu = frozen_circle(directory)
    start = time.monotonic()
    c = WilsonLinkCircle(links, geometry(6), -3 / 4, site, mu, (0, 21, 111, 126))
    errs = []
    signs = []
    for r in (r for r in fixture if r["kind"] == "phase"):
        t = r["theta"]
        obs = c.measure(np.r_[np.cos(t), np.sin(t) * vec])
        assert obs["sign"] == r["sign"]
        signs.append(obs["sign"])
        errs.append(
            (
                abs(obs["log_abs_pf"] - r["log_abs_pf"]),
                np.max(abs(np.asarray(obs["channels"]) - r["channels"])),
                obs["source_residual"],
            )
        )
    summary = dict(
        phases=len(signs),
        signs=signs,
        maximum_log_pf_difference=max(v[0] for v in errs),
        maximum_channel_difference=max(v[1] for v in errs),
        maximum_direct_residual=max(v[2] for v in errs),
        baseline_residual=c.base_residual,
        elapsed_seconds=time.monotonic() - start,
    )
    assert (
        len(signs) == 18
        and set(signs) == {-1, 1}
        and summary["maximum_channel_difference"] < 1e-7
        and summary["maximum_log_pf_difference"] < 2e-8
    )
    return summary


if __name__ == "__main__":
    print(
        json.dumps(
            run(
                Path(sys.argv[1])
                if len(sys.argv) > 1
                else Path(__file__).resolve().parents[1]
            ),
            indent=2,
        )
    )
