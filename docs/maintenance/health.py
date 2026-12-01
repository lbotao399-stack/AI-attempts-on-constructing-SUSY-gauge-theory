#!/usr/bin/env python3
"""Generate a live repository health view (maintenance requirement MT-05).

Reads open pull requests, branches and open issues through the GitHub CLI
(`gh`, already authenticated by the operator) and prints a Markdown report,
or JSON with --json.  It never writes to GitHub, never changes a branch and
assigns no scientific credit.  Ownership stays with the Issue assignee.

    python3 -I -B docs/maintenance/health.py                 # Markdown to stdout
    python3 -I -B docs/maintenance/health.py --json          # machine-readable
    python3 -I -B docs/maintenance/health.py --out FILE.md   # also writes FILE.json
    python3 -I -B docs/maintenance/health.py --no-ancestry   # skip the comparison against main

Flags in the report are diagnostics, not cleanup authorization (see
docs/maintenance/README.md, MT-04).
"""

import argparse
import datetime
import json
import subprocess
import sys

REPO = "lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory"
DEFAULT = "main"
IDLE_DAYS = 2.0
LARGE_FILES = 500

PR_QUERY = """
query($owner: String!, $name: String!, $after: String) {
  repository(owner: $owner, name: $name) {
    pullRequests(states: OPEN, first: 50, after: $after,
                 orderBy: {field: UPDATED_AT, direction: DESC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number title isDraft createdAt updatedAt
        author { login }
        baseRefName headRefName headRefOid
        changedFiles additions deletions
        reviewDecision
        comments { totalCount }
        commits(last: 1) { nodes { commit { committedDate } } }
        closingIssuesReferences(first: 10) { nodes { number } }
      }
    }
  }
}
"""


def gh(args):
    out = subprocess.run(["gh"] + args, check=True, capture_output=True, text=True)
    return out.stdout


def graphql(query, **variables):
    args = ["api", "graphql", "-f", "query=" + query]
    for key, value in variables.items():
        if value is not None:
            args += ["-F", "{}={}".format(key, value)]
    return json.loads(gh(args))


def rest_pages(path):
    items = json.loads(gh(["api", "--paginate", "--slurp", path]))
    return [item for page in items for item in page]


def parse_time(text):
    return datetime.datetime.strptime(text, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=datetime.timezone.utc)


def compare_many(base, heads):
    """Map each branch name in heads to its commit count ahead of base (GraphQL Ref.compare, no file lists)."""
    owner, name = REPO.split("/")
    result = {}
    heads = sorted(set(heads))
    for start in range(0, len(heads), 25):
        chunk = heads[start:start + 25]
        parts = []
        for i, head in enumerate(chunk):
            parts.append('c{}: compare(headRef: {}) {{ aheadBy behindBy status }}'.format(i, json.dumps(head)))
        query = 'query {{ repository(owner: {}, name: {}) {{ ref(qualifiedName: {}) {{ {} }} }} }}'.format(
            json.dumps(owner), json.dumps(name), json.dumps("refs/heads/" + base), " ".join(parts))
        data = graphql(query)["data"]["repository"]["ref"]
        for i, head in enumerate(chunk):
            node = data.get("c{}".format(i))
            result[head] = None if node is None else node["aheadBy"]
    return result


def collect(now, ancestry=True):
    owner, name = REPO.split("/")
    prs, after = [], None
    while True:
        data = graphql(PR_QUERY, owner=owner, name=name, after=after)
        block = data["data"]["repository"]["pullRequests"]
        prs += block["nodes"]
        if not block["pageInfo"]["hasNextPage"]:
            break
        after = block["pageInfo"]["endCursor"]

    branches = rest_pages("repos/{}/branches?per_page=100".format(REPO))
    issues = [i for i in rest_pages("repos/{}/issues?state=open&per_page=100".format(REPO))
              if "pull_request" not in i]

    heads = {pr["headRefName"]: pr["number"] for pr in prs}
    bases = {pr["baseRefName"] for pr in prs} - {DEFAULT}
    ahead_of_main = compare_many(DEFAULT, set(heads) | bases) if ancestry else {}
    rows = []
    for pr in prs:
        last_commit = pr["commits"]["nodes"][0]["commit"]["committedDate"] if pr["commits"]["nodes"] else pr["createdAt"]
        idle = (now - parse_time(pr["updatedAt"])).total_seconds() / 86400
        base = pr["baseRefName"]
        flags = []
        if base != DEFAULT:
            flags.append("stacked on #{}".format(heads[base]) if base in heads else "base {} has no open PR".format(base))
        if idle > IDLE_DAYS:
            flags.append("idle {:.1f} d".format(idle))
        if pr["changedFiles"] >= LARGE_FILES:
            flags.append("large")
        ahead = ahead_of_main.get(pr["headRefName"]) if ancestry else None
        if ahead == 0:
            flags.append("head already in main")
        rows.append({
            "number": pr["number"],
            "title": pr["title"],
            "author": (pr["author"] or {}).get("login", "ghost"),
            "draft": pr["isDraft"],
            "base": base,
            "head": pr["headRefName"],
            "head_sha": pr["headRefOid"],
            "changed_files": pr["changedFiles"],
            "additions": pr["additions"],
            "deletions": pr["deletions"],
            "comments": pr["comments"]["totalCount"],
            "review_decision": pr["reviewDecision"],
            "closes": [n["number"] for n in pr["closingIssuesReferences"]["nodes"]],
            "created": pr["createdAt"],
            "updated": pr["updatedAt"],
            "last_commit": last_commit,
            "idle_days": round(idle, 2),
            "commits_not_in_main": ahead,
            "flags": flags,
        })

    pr_bases = {r["base"] for r in rows}
    base_in_main = {}
    if ancestry:
        for base in sorted(pr_bases - {DEFAULT}):
            base_in_main[base] = None if ahead_of_main.get(base) is None else ahead_of_main[base] == 0
        for r in rows:
            if base_in_main.get(r["base"]):
                r["flags"].append("base already in main: retarget to main keeps the diff")
    loose = []
    for b in branches:
        if b["name"] == DEFAULT or b["name"] in heads:
            continue
        loose.append({"branch": b["name"], "sha": b["commit"]["sha"],
                      "protected": b.get("protected", False),
                      "base_of_open_pr": b["name"] in pr_bases})

    by_base = {}
    for r in rows:
        by_base[r["base"]] = by_base.get(r["base"], 0) + 1

    return {
        "schema": "susy-repo-health-v1",
        "repository": REPO,
        "observed_at_utc": now.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "counts": {
            "open_prs": len(rows),
            "open_prs_by_base": dict(sorted(by_base.items(), key=lambda kv: (-kv[1], kv[0]))),
            "open_prs_idle": sum(1 for r in rows if r["idle_days"] > IDLE_DAYS),
            "open_prs_large": sum(1 for r in rows if r["changed_files"] >= LARGE_FILES),
            "open_prs_head_in_main": sum(1 for r in rows if r["commits_not_in_main"] == 0),
            "branches": len(branches),
            "branches_without_open_pr": len(loose),
            "open_issues": len(issues),
        },
        "thresholds": {"idle_days": IDLE_DAYS, "large_changed_files": LARGE_FILES},
        "stacked_bases_in_main": {k: v for k, v in sorted(base_in_main.items())},
        "open_prs": rows,
        "branches_without_open_pr": loose,
        "limitations": [
            "Point-in-time API read; GitHub changedFiles counts diff paths, not results.",
            "A flag is a diagnostic, not a cleanup or merge authorization.",
            "Stack relations are inferred from base branch names only.",
        ],
    }


def cell(text):
    return str(text).replace("|", "\\|").replace("\n", " ")


def render(report):
    c = report["counts"]
    out = []
    out.append("# Repository health view")
    out.append("")
    out.append("Generated by `docs/maintenance/health.py` at {} from the GitHub API. Diagnostics only; no merge, close or deletion is implied.".format(report["observed_at_utc"]))
    out.append("")
    out.append("| quantity | value |")
    out.append("|---|---:|")
    out.append("| open PRs | {} |".format(c["open_prs"]))
    out.append("| open PRs idle > {:g} d | {} |".format(report["thresholds"]["idle_days"], c["open_prs_idle"]))
    out.append("| open PRs with >= {} changed files | {} |".format(report["thresholds"]["large_changed_files"], c["open_prs_large"]))
    out.append("| open PRs whose head is already in `main` | {} |".format(c["open_prs_head_in_main"]))
    out.append("| branches (incl. `main`) | {} |".format(c["branches"]))
    out.append("| branches without an open PR | {} |".format(c["branches_without_open_pr"]))
    out.append("| open issues | {} |".format(c["open_issues"]))
    out.append("")
    out.append("Open PRs by base: " + ", ".join("`{}` {}".format(k, v) for k, v in c["open_prs_by_base"].items()) + ".")
    out.append("")
    out.append("## Open pull requests (most recently updated first)")
    out.append("")
    out.append("| PR | author | base | files | +lines | commits not in `main` | last commit | idle (d) | head | flags | title |")
    out.append("|---:|---|---|---:|---:|---:|---|---:|---|---|---|")
    for r in report["open_prs"]:
        out.append("| #{} | {} | `{}` | {} | {} | {} | {} | {:.1f} | `{}` | {} | {} |".format(
            r["number"], r["author"], cell(r["base"]), r["changed_files"], r["additions"],
            "" if r["commits_not_in_main"] is None else r["commits_not_in_main"], r["last_commit"][:10], r["idle_days"], r["head_sha"][:8],
            cell("; ".join(r["flags"])), cell(r["title"][:90])))
    out.append("")
    stacks = [r for r in report["open_prs"] if r["base"] != DEFAULT]
    if stacks:
        out.append("## Stacks")
        out.append("")
        for r in sorted(stacks, key=lambda r: r["number"]):
            state = report["stacked_bases_in_main"].get(r["base"])
            out.append("- #{} -> `{}`{}".format(r["number"], r["base"], " (base already in `main`)" if state else ""))
        out.append("")
    out.append("## Branches without an open PR")
    out.append("")
    out.append("| branch | sha | base of an open PR |")
    out.append("|---|---|---|")
    for b in sorted(report["branches_without_open_pr"], key=lambda b: b["branch"]):
        out.append("| `{}` | `{}` | {} |".format(cell(b["branch"]), b["sha"][:12], "yes" if b["base_of_open_pr"] else ""))
    out.append("")
    out.append("Limitations: " + " ".join(report["limitations"]))
    out.append("")
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--json", action="store_true", help="print JSON instead of Markdown")
    parser.add_argument("--out", help="write Markdown to this path and JSON next to it")
    parser.add_argument("--no-ancestry", action="store_true", help="skip the ancestry comparison against main")
    args = parser.parse_args()
    now = datetime.datetime.now(datetime.timezone.utc).replace(microsecond=0)
    report = collect(now, ancestry=not args.no_ancestry)
    if args.out:
        with open(args.out, "w", encoding="utf-8") as fh:
            fh.write(render(report))
        with open(args.out.rsplit(".", 1)[0] + ".json", "w", encoding="utf-8") as fh:
            json.dump(report, fh, indent=1, sort_keys=True)
            fh.write("\n")
    sys.stdout.write(json.dumps(report, indent=1, sort_keys=True) + "\n" if args.json else render(report))


if __name__ == "__main__":
    main()
